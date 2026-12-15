"""Common-clock information value for finite payoff tables and scheduled buffers.

Payoffs are rows indexed by actions, columns indexed by live masks
in increasing order. All probabilities and entries are rational strings.
"""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
import json


def cells(law, mask):
    out = defaultdict(list)
    for x, p in enumerate(law):
        if p:
            out[x & mask].append(x)
    return out


def approximate_power(z, exponent, bits):
    """Enclose z^exponent by exact rational bisection with dyadic resolution."""
    if not exponent or z == 1:
        return Q(1)
    if not z:
        return Q(0)
    t = z ** exponent.numerator
    lo, hi = Q(0), Q(1)
    for _ in range(bits):
        mid = (lo+hi)/2
        power = mid ** exponent.denominator
        if power == t:
            return mid
        if power < t:
            lo = mid
        else:
            hi = mid
    return max(lo, z)


def value(actions, masses):
    return max(sum(p*a[x] for x, p in enumerate(masses)) for a in actions)


def winners(actions, x):
    best = max(a[x] for a in actions)
    return {i for i, a in enumerate(actions) if a[x] == best}


def free(actions, law, known):
    return all(set.intersection(*(winners(actions, x) for x in group))
               for group in cells(law, known).values())


def obstructions(actions, law):
    """Inclusion-minimal hidden sets allowing a strict loss."""
    full = len(law)-1
    out = []
    for missing in range(full+1):
        if not any(missing & m == m for m in out) and not free(actions, law, full ^ missing):
            out.append(missing)
    return out


def filter_law(law, ages, r=None, bits=48):
    """Forward filter. With r use integer ages, otherwise use survival factors."""
    finite = r is not None
    if finite:
        assert 0 < r <= 1 and all(a >= 0 and int(a) == a for a in ages)
    else:
        assert all(0 <= z <= 1 for z in ages)
    full = len(law)-1
    assert full == (1 << len(ages))-1 and sum(law) == 1 and min(law) >= 0
    indices = range(full+1)
    current = {tuple(p*int(x == j) for j in indices): Q(1) for x,p in enumerate(law) if p}
    order = sorted(set(ages) | {0 if finite else Q(1)}, reverse=finite)
    for older, newer in zip(order, order[1:]):
        visible = sum(1 << i for i, a in enumerate(ages)
                      if (a <= newer if finite else a >= newer))
        z = (1-r)**int(older-newer) if finite else older/newer
        parts = cells(law, visible)
        mass = {v: sum(law[x] for x in group) for v, group in parts.items()}
        quiet = {v: ((1-r+r*p)**int(older-newer) if finite
                     else approximate_power(z, 1-p, bits)) for v, p in mass.items()}
        # On silence retain the old posterior with probability z/quiet.
        # After a visible change only the last visible pattern matters.
        changed = defaultdict(Q)
        nxt = defaultdict(Q)
        for dist, multiplicity in current.items():
            old = next(x for x in indices if dist[x]) & visible
            assert all(x & visible == old for x in indices if dist[x])
            t, w = quiet[old], sum(dist)
            assert z <= t <= z+(1-z)*mass[old]
            if t:
                post = tuple(z*dist[x] + ((t-z)*w*law[x]/mass[old]
                             if x & visible == old else 0) for x in indices)
                nxt[post] += multiplicity
            for v,p in mass.items():
                changed[v] += multiplicity*w*((1-z)*p+(z-t)*(v == old))
        for v,w in changed.items():
            if w:
                nxt[tuple(w*p/mass[v] if x & visible == v else 0
                          for x,p in enumerate(law))] += 1
        current = nxt
        assert sum(sum(d)*m for d,m in current.items()) == 1
    return [tuple(p*m for p in d) for d,m in current.items()], len(order)-1


def analyze(actions, law, ages, r=None, bits=48):
    actions = [tuple(map(Q, a)) for a in actions]
    law = tuple(map(Q, law))
    ages = tuple(map(Q, ages))
    if r is not None:
        r = Q(r)
    assert actions and all(len(a) == len(law) and min(a) >= 0 for a in actions)
    rows, count = filter_law(law, ages, r, bits)
    held = sum(value(actions, d) for d in rows)
    live = sum(p*max(a[x] for a in actions) for x,p in enumerate(law))
    now = 0 if r is not None else 1
    known = sum(1 << i for i,a in enumerate(ages) if a == now)
    hidden = (len(law)-1) ^ known
    basic = sum(max(sum(law[x]*a[x] for x in group) for a in actions)
                for group in cells(law, known).values())
    survival = max(((1-r)**int(a) if r is not None else a for a in ages if a != now),
                   default=Q(1))
    upper = live-(1-survival)*(live-basic)
    error = 0 if r is not None else count*max(map(max, actions))*Q(1, 2**bits)
    lo, hi = max(basic, held-error), min(upper, held+error)
    obs = obstructions(actions, law)
    assert lo <= hi and (basic == live) == (not any(m & hidden == m for m in obs))
    return dict(lower=lo, upper=hi, live=live, current_only=basic,
                free=basic == live, minimal_stale=obs)


def brute(actions, law, ages, r):
    """Uncompressed stationary history, oldest report through present."""
    horizon = max(ages)
    out = defaultdict(lambda: [0]*len(law))
    for path in product(range(len(law)), repeat=horizon+1):
        p = law[path[0]]
        for x,y in zip(path, path[1:]):
            p *= r*law[y]+(1-r)*(x == y)
        if p:
            key = tuple(tuple(int(bool(x & (1 << i))) for i,a in enumerate(ages)
                              if a <= horizon-j) for j,x in enumerate(path))
            out[key][path[-1]] += p
    return sum(value(actions, d) for d in out.values())


def cycles(states, actions, step, nmask, slots):
    """Enumerate reachable simple cycles with payoffs for every fixed mask.

    states is the initial state of one network. No state observation is
    used to run a word. The product vertex is a simulation of all masks.
    """
    start = (states,)*nmask
    vertices = [start]
    idx = {start: 0}
    edges = []
    for vertex in vertices:
        outgoing = []
        for a in actions:
            results = [step(x, q, a, slots) for x,q in enumerate(vertex)]
            dst = tuple(q for q,_ in results)
            if dst not in idx:
                idx[dst] = len(vertices)
                vertices.append(dst)
            outgoing.append((idx[dst], tuple(t for _,t in results), a))
        edges.append(outgoing)
    vectors = {}
    for i in range(len(vertices)):
        def visit(j, seen, total, word):
            for k, vec, action in edges[j]:
                if k < i:
                    continue
                accum = tuple(x+y for x,y in zip(total,vec))
                seq = word+(action,)
                if k == i:
                    pay = tuple(Q(x, slots*len(seq)) for x in accum)
                    if pay not in vectors or len(seq) < len(vectors[pay]):
                        vectors[pay] = seq
                elif k not in seen:
                    visit(k, seen | {k}, accum, seq)
        visit(i, {i}, (0,)*nmask, ())
    assert vectors
    return vectors, len(vertices)


def relay(x, q, a, slots):
    """One shared unit relay with two input and two output links."""
    delivered = 0
    for _ in range(slots):
        if not q and x & a[0]:
            q = 1
        if q and x & a[1]:
            q = 0
            delivered += 1
    return q, delivered


def tests():
    star = [[x & 1 for x in range(8)], [(x >> 1).bit_count() for x in range(8)]]
    laws = [[Q(1, 8)]*8, [Q(1+(x.bit_count() == 2)*8, 32) for x in range(8)],
            [Q(x in [0,3,5,6], 4) for x in range(8)]]
    checks = 0
    for law in laws:
        for ages in product(range(3), repeat=3):
            result = analyze(star, law, ages, Q(1,3))
            assert result['lower'] == result['upper'] == brute(star, law, ages, Q(1,3))
            checks += 1
    uniform = [Q(1,16)]*16
    cases = []
    for b in (2,3,7):
        table,n = cycles(0, list(product((1,2),(4,8))), relay, 16, b)
        assert analyze(table, uniform, [0]*4)['lower'] == Q(1,4)+Q(1,16*b)
        z = Q(1,2)
        result = analyze(table, uniform, [z]*4)
        assert result['lower'] <= Q(13,32)+Q(1,64*b) <= result['upper']
        assert result['live'] == Q(9,16)
        assert result['minimal_stale'] == [3,12]
        cases.append(dict(slots=b, states=n, vectors=len(table), mixed=analyze(
            table, uniform, [1,Q(2,3),Q(1,2),Q(1,4)])))
    # Two correlated fair bits, a third independent fair fallback.
    corr = [Q(i,40) for i in (9,1,1,9)*2]
    single = [[(x >> i) & 1 for x in range(8)] for i in range(3)]
    for root in (Q(0),Q(1,4),Q(1,2),Q(3,4),Q(1)):
        x = root*root
        test = analyze(single,corr,[1,x,0])
        expected = Q(3,4) + max(0,9*x-4*root)/200
        assert test['lower'] <= expected <= test['upper']
    nonlinear = analyze(star, laws[0], [1,Q(1,3),Q(1,4)])
    assert nonlinear['lower'] <= Q(25,24) <= nonlinear['upper']
    return dict(status='pass', finite_checks=checks, rerouting=cases, star=nonlinear)


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--input', help='path to a JSON object with actions, law, ages and optional r')
    args = ap.parse_args()
    if args.input:
        with open(args.input, encoding='utf-8') as source:
            data = json.load(source)
        answer = analyze(**data)
    else:
        answer = tests()
    print(json.dumps(answer, default=str, indent=2, sort_keys=True))
