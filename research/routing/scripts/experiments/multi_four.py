"""Exact hidden-redraw support certificates and packet replays for K_{2,4}."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
import json
from math import comb
from typing import NamedTuple

# Probe cutoffs after two and three tests, then the opening rules at
# three and four remembered labels. See multi-four.md for their meaning.
RULES = {
    "A": (0, 0, 1, 2), "B": (1, 0, 1, 2), "C": (2, 0, 1, 2),
    "D": (2, 0, 0, 1), "E": (2, 2, 0, 1), "F": (2, 2, 1, 3),
    "G": (2, 2, 1, 2), "H": (2, 3, 1, 2), "I": (2, 3, 0, 1),
    "J": (2, 3, 0, 0),
}
# A triple (Y,w,f) stands for y = Y - w/b, failures f.
POINTS = {
    "A": (1, 0, 1),
    "B": (Q(31, 24), Q(35, 64), Q(83, 64)),
    "C": (Q(11, 8), Q(41, 64), Q(89, 64)),
    "D": (Q(11, 8), 0, Q(83, 56)),
    "E": (Q(353, 224), Q(1401, 3584), Q(42311, 25088)),
    "F": (Q(353, 224), Q(3793, 3584), Q(725, 448)),
    "G": (Q(5621, 3536), Q(25049, 28288), Q(46265, 28288)),
    "H": (Q(13, 8), Q(119, 128), Q(215, 128)),
    "I": (Q(13, 8), Q(115, 256), Q(3133, 1792)),
    "J": (Q(13, 8), 0, Q(1377, 728)),
}
RANGES = [(2, 5, "ADJ"), (6, 9, "ADEIJ"), (10, 10, "ABCGIJ"),
          (11, 144, "ABCGHIJ"), (145, None, "ABCFGHIJ")]


class Row(NamedTuple):
    z: tuple  # cumulative counts, empty for a probe
    rewards: tuple
    prob: dict


def fresh(h, l, k):
    return {(h+i, l+k-i): Q(comb(k, i), 2**k) for i in range(k+1)}


def hold(h, z):
    """Stop at the first mismatch with the copy, or after the entire string."""
    p = defaultdict(Q, fresh(0, 0, h+z[0]))
    for j, k in zip(z, z[1:]):
        mass = Q(1, 2**(h+j))  # one labelled prefix still agrees
        p[h, j] -= mass
        for x, w in fresh(h, j, k-j).items():
            p[x] += mass*w
    assert sum(p.values()) == 1 and min(p.values()) >= 0
    return Row(z, (z[-1], sum(z[-1]-i for i in z), h),
               {x: w for x, w in p.items() if w})


def actions(h, l):
    if h+l < 4:
        yield Row((), (0, 0, 0), fresh(h, l, 1))
    # Including 012 formally at b=2 only strengthens the dual check.
    for size in range(1, min(2, l)+2):
        for z in combinations(range(min(2, l)+1), size):
            yield hold(h, z)


MENU = {(h, n-h): {a.z: a for a in actions(h, n-h)}
        for n in range(5) for h in range(n+1)}


def schedule(rule, h, l):
    k2, k3, w3, w4 = rule
    l = min(l, 2)
    n = h+l
    if n < 2 or (n == 2 and 1 <= h <= k2) or (n == 3 and 2 <= h <= k3):
        return ()
    w = 0 if n == 2 else w3 if n == 3 else w4
    if not l or not w:
        return (l,)
    if w == 3 and l == 2:
        return (0, 1, 2)
    return (max(0, l-w), l)


def solve(rows):
    """Gauss-Jordan elimination with multiple rational right-hand sides."""
    n = len(rows)
    for i in range(n):
        j = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for j, r in enumerate(rows):
            if j != i and r[i]:
                rows[j] = [x-r[i]*y for x, y in zip(r, rows[i])]
    return [tuple(r[n:]) for r in rows]


@cache
def evaluate(rule):
    """One unit of elapsed time per hold, zero per probe. Normalize at empty."""
    rows = []
    for x, choices in MENU.items():
        a = choices[schedule(rule, *x)]
        rows.append([Q(bool(a.z))]+[Q(x == k)-a.prob.get(k, 0) for k in MENU]
                    +list(a.rewards))
    rows.append([Q(0)]+[Q(k == (0, 0)) for k in MENU]+[0, 0, 0])
    point, *bias = solve(rows)
    return point, dict(zip(MENU, bias))


def average(p, v):
    return sum(w*v[k] for k, w in p.items())


def sizes(m, d, b):
    """Count explicit and compact LP rows, excluding the bias normalization."""
    states = comb(d+2, 2)
    probes = comb(d+1, 2)
    strings = variables = transitions = openings = 0
    for l in range(d+1):
        u, copies = min(m, l), d+1-l
        a = u+1 if b is None else min(b, u+1)
        strings += copies*sum(comb(u+1, i) for i in range(1, a+1))
        variables += copies*sum(u+2-i for i in range(1, a+1))
        transitions += copies*sum(comb(u+2-i, 2) for i in range(1, a))
        openings += copies*(u+1)
    compact = probes+variables+transitions+openings
    assert compact <= states*(m+2)**3
    assert states+1+variables <= states*(m+2)**2
    return dict(states=states, probes=probes, holds=strings, D=variables,
                continuations=transitions, openings=openings,
                compact_rows=compact, compact_variables=states+1+variables)


def check_compact(b, x, L, C, v):
    """Verify the backward maximum independently of the explicit string sum."""
    holds = variables = transitions = openings = 0
    for (h, l), choices in MENU.items():
        u = min(2, l)
        a = u+1 if b is None else min(b, u+1)
        D = {}
        for i in range(a, 0, -1):
            for j in range(i-1, u+1):
                terms = [Q(0)]
                if i < a:
                    for k in range(j+1, u+1):
                        loss = v[h, j]-average(fresh(h, j, k-j), v)
                        terms.append(L*(1-i*x)*(k-j)-loss/2**(h+j)+D[i+1, k])
                        transitions += 1
                D[i, j] = max(terms)
                variables += 1
        best = max(L*j-C*h+average(fresh(0, 0, h+j), v)+D[1, j]
                   for j in range(u+1))
        openings += u+1
        legal = [o for z, o in choices.items() if z and len(z) <= a]
        holds += len(legal)
        assert best == max(scalar(o.rewards, x, L, C)+average(o.prob, v)
                           for o in legal)
    sz = sizes(2, 4, b)
    assert (holds, variables, transitions, openings) == (
        sz["holds"], sz["D"], sz["continuations"], sz["openings"])


def pair(point, x):
    Y, w, f = point
    return Y-w*x, Q(f)


def scalar(point, x, L, C):
    y, f = pair(point, x)
    return L*y-C*f


def certificate(b, left, right, restricted=False):
    """Scale the support by delta y, keeping every residual affine in x=1/b."""
    x = Q(0) if b is None else Q(1, b)
    y0, f0 = pair(POINTS[left], x)
    y1, f1 = pair(POINTS[right], x)
    L, C = f1-f0, y1-y0
    assert L > 0 and (C > 0 or (not x and C == 0))
    g = L*y0-C*f0
    rule = RULES[right]
    # Only unreachable four-label states of three-label policies change.
    if b == 2 and right == "D":
        rule = (*rule[:3], 0)
    if b in (144, 145, None) and right in "BC":
        rule = (*rule[:3], 3)
    point, bias = evaluate(rule)
    assert point == POINTS[right]
    v = {k: scalar(t, x, L, C) for k, t in bias.items()}
    checked = tight = 0
    bad = []
    for key, choices in MENU.items():
        for z, a in choices.items():
            slack = (v[key]+g*bool(z)-scalar(a.rewards, x, L, C)
                     -average(a.prob, v))
            if slack < 0:
                bad.append((key, z, -slack))
            if z == schedule(rule, *key):
                assert slack == 0
            checked += 1
            tight += slack == 0
    assert checked == 69
    if restricted:
        assert [(k, z) for k, z, gap in bad] == [((2, 2), (0, 1, 2))], bad
    else:
        assert not bad, (b, left, right, bad)
        check_compact(b, x, L, C, v)
    return dict(edge=left+right, L=L, C=C, gain=g, w4=rule[-1],
                rows=checked, tight=tight, exceptions=bad)


def supports(b, letters):
    L = C = Q(1)  # the low-rate edge
    result = []
    for a, c in zip(letters, letters[1:]):
        item = certificate(b, a, c)
        determinant = item["L"]*C-L*item["C"]
        assert determinant > 0 or (b is None and determinant == 0)
        L, C = item["L"], item["C"]
        result.append(item)
    return dict(b=b, checks=result)


def line(letters, x, target):
    for a, c in zip(letters, letters[1:]):
        y0, f0 = pair(POINTS[a], x)
        y1, f1 = pair(POINTS[c], x)
        if y0 <= target <= y1 and y0 < y1:
            p = (target-y0)/(y1-y0)
            return a+c, p, f0+p*(f1-f0)
    raise ValueError(target)


def thresholds():
    def crossing(a, c, d):
        def det(x):
            u, v = pair(POINTS[a], x)
            y, f = pair(POINTS[c], x)
            w, t = pair(POINTS[d], x)
            return (f-v)*(w-y)-(t-f)*(y-u)
        return 1-det(Q(1))/det(Q(0))
    assert crossing("D", "E", "J") == crossing("D", "I", "J") == Q(149, 29)
    assert crossing("A", "B", "D") == crossing("A", "C", "D") == 9
    assert crossing("G", "H", "I") == 10
    assert crossing("C", "F", "G") == Q(2309, 16)
    return {t: crossing(*t) for t in ("DEJ", "DIJ", "ABD", "ACD", "GHI", "CFG")}


def first(mask, limit):
    answer = 0
    while mask and limit:
        i = mask & -mask
        mask ^= i
        answer |= i
        limit -= 1
    return answer


def play(b, rule, old, working, live):
    """One fresh epoch or copy, extending through a possible probe overrun.

    old and working are the pre-slot occupied and remembered working masks.
    All decisions use queue observations. The mask live enters only at service.
    """
    assert not old & working and working.bit_count() <= 2
    plan = schedule(rule, old.bit_count(), working.bit_count())
    assert bool(plan) == bool(old | working)
    occupied, seen = old, 0
    admitted = failed = exited = attempts = i = 0
    while True:
        if plan:
            sends = first(working, plan[min(i, len(plan)-1)])
        elif not seen:
            sends = 3  # start with AB
        else:
            known = seen ^ occupied
            sends = first(known, 2)
            if not schedule(rule, occupied.bit_count(), known.bit_count()):
                sends |= first(15 ^ seen, 1)
        assert sends.bit_count() <= 2 and not sends & occupied
        tests = sends | occupied
        seen |= tests
        admitted += sends.bit_count()
        attempts += sends.bit_count()+tests.bit_count()
        exited += (tests & live).bit_count()
        occupied = tests & ~live
        failed += occupied.bit_count()
        if occupied != old:
            plan = ()
        i += 1
        assert i <= b+4
        n, k = seen.bit_count(), occupied.bit_count()
        if i % b == 0 and (plan or schedule(rule, k, n-k)):
            break
    assert exited+k == admitted+old.bit_count()
    assert attempts+k == 2*admitted+failed+old.bit_count()
    return (occupied, first(seen ^ occupied, 2)), (k, n-k), admitted, failed, i


def packets(b, name):
    """Compare labelled queue transitions to policy rows, including startup."""
    rule = RULES[name]

    @cache
    def settled(key):
        z = schedule(rule, *key)
        if z:
            return {key: Q(1)}
        return continue_probes(MENU[key][()].prob)

    def continue_probes(p):
        out = defaultdict(Q)
        for k, w in p.items():
            for t, q in settled(k).items():
                out[t] += w*q
        return dict(out)

    pairs = overruns = 0
    for old, working in product(range(16), repeat=2):
        if old & working or working.bit_count() > 2:
            continue
        x = old.bit_count(), working.bit_count()
        z = schedule(rule, *x)
        if (old | working) and not z:
            continue
        assert len(z) <= b
        expected = continue_probes(MENU[x][z].prob) if z else settled(x)
        counts = Counter()
        for live in range(16):
            memory, nxt, _, _, t = play(b, rule, old, working, live)
            counts[nxt] += 1
            if t != b:
                assert b == 2 and name == "J" and t == 4
                overruns += 1
            repeat, _, a, f, t = play(b, rule, *memory, live)
            assert repeat == memory and t == b
            h, l = nxt
            plan = schedule(rule, h, l)
            Y, w, fail = MENU[nxt][plan].rewards
            assert (a, f) == (b*Y-w, b*fail)
            pairs += 1
        assert {k: Q(v, 16) for k, v in counts.items()} == expected
    return pairs, overruns


def full_endpoint():
    """Independent monotone word calculation, with all compulsory opener tests."""
    rows = [[0]*5 for _ in range(5)]
    for word in product((0, 1), repeat=4):
        j = next((i for i in range(2, 5) if sum(word[:i]) >= 2), 4)
        previous = 0
        for h, row in enumerate(rows):
            n = max(min(4, h+2), j)
            k = n-sum(word[:n])
            assert previous <= k
            row[k] += 1
            previous = k
    assert rows == [[4, 4, 3, 4, 1], [2, 6, 3, 4, 1]]+[[1, 4, 6, 4, 1]]*3
    p = [Q(9, 91), Q(2, 7), Q(63, 208), Q(1, 4), Q(1, 16)]
    assert sum(p) == 1
    assert p == [sum(u*i for u, i in zip(p, col))/16 for col in zip(*rows)]
    assert sum(i*w for i, w in enumerate(p)) == POINTS["J"][2]
    assert sum(comb(4, i)*min(i, 2) for i in range(5)) == 16*POINTS["J"][0]
    return dict(counts=rows, stationary=p)


def floors(b, letters):
    x = Q(1, b)
    result = {}
    for y in (Q(5, 4), Q(11, 8), Q(3, 2)):
        edge, weight, f = line(letters, x, y)
        reference = line("ADJ" if b <= 9 else "ABCDJ", x, y)[2]
        strict = (b >= 10 and y == Q(11, 8)) or (b >= 6 and y == Q(3, 2))
        assert f < reference if strict else f == reference
        result[str(y)] = dict(edge=edge, right_weight=weight, f=f,
                              price=2+f/y, saving_per_slot=reference-f)
    if b == 10:
        assert result["5/4"]["price"] == Q(1083, 355)
        assert result["3/2"]["price"] == Q(332375, 107586)
        assert result["11/8"]["saving_per_slot"] == Q(9061, 1004136)
        assert max(scalar(POINTS[c], x, Q(63, 50), 1) for c in letters) == Q(67, 256)
    if b >= 145:
        y, f = pair(POINTS["F"], x)
        assert line("CG", x, y)[2]-f == Q(681*(16*b-2309), 3584*(2024*b-2309))
    return result


def main():
    assert set(POINTS) == set(RULES)
    for name, rule in RULES.items():
        assert evaluate(rule)[0] == POINTS[name]
    certs = []
    tests = {}
    for lo, hi, letters in RANGES:
        ends = [lo] if hi == lo else [lo, hi]
        certs.append(dict(vertices=letters, endpoints=[supports(b, letters) for b in ends]))
        for b in sorted(set(ends+[3, 9, 10, 17, 18])-{None}):
            if b < lo or (hi is not None and b > hi):
                continue
            pairs, extra = zip(*(packets(b, c) for c in letters))
            tests[b] = dict(vertices=letters, floors=floors(b, letters),
                            labelled_pairs=sum(pairs), probe_overruns=sum(extra))
    fewer = [certificate(b, "C", "G", restricted=True) for b in (145, None)]
    for m in range(1, 13):
        for d in (m, m+1, 2*m):
            for b in (2, 3, m+1, None):
                sizes(m, d, b)
    dimensions = {"2x4 b=2": sizes(2, 4, 2), "2x4 b>=3": sizes(2, 4, None),
                  "10x20 b>=11": sizes(10, 20, None)}
    assert dimensions["10x20 b>=11"]["compact_rows"] == 30504
    output = dict(status="pass", rules=RULES, rates=POINTS, support=certs,
                  restricted_CG=fewer, thresholds=thresholds(), LP_sizes=dimensions,
                  full=full_endpoint(), tests=tests,
                  total_pairs=sum(t["labelled_pairs"] for t in tests.values()))
    print(json.dumps(output, default=str, indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
