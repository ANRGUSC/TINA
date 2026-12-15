"""Rank bounds and joint price crossings. All comparisons use exact arithmetic."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import prod
import json


def bits(mask):
    while mask:
        i = mask & -mask
        mask ^= i
        yield i


def subsets(mask):
    t = mask
    while True:
        yield t
        if not t:
            return
        t = (t-1) & mask


def matchable(graph):
    choices = {0}
    for row in graph:
        choices |= {a | i for a in choices for i in bits(row & ~a)}
    return tuple(sorted(choices))


def examples():
    """Every distinct labelled relay family with <=2 sources and <=4 usable labels,
    and three larger examples. Neighbourhoods are encoded by bit masks.
    """
    seen = set()
    for rows in ((7, 7), (15, 15)):
        yield rows
        seen.add(matchable(rows))
    for d in range(1, 5):
        for rows in combinations_with_replacement(range(1 << d), 2):
            if rows[0] | rows[1] != (1 << d)-1:
                continue
            key = matchable(rows)
            if key not in seen:
                yield rows
                seen.add(key)
    yield 7, 14, 28          # Three overlapping neighbourhoods on five labels.
    yield 3, 12, 31          # Two disjoint pairs and a common source.
    yield 7, 7, 56, 56       # Two K_{2,3} circuits.


def rank_checks(graph, totals, examples_out):
    menu = matchable(graph)
    full = sum(i for i in menu if i.bit_count() == 1)
    d = full.bit_count()
    assert full == (1 << d)-1
    labels = tuple(bits(full))
    masks = tuple(range(full+1))
    size = int.bit_count
    basis = [max((a for a in menu if not a & ~x), key=size) for x in masks]
    rank = [size(a) for a in basis]
    M, base = rank[full], basis[full]
    totals['graphs'] += 1
    totals['graphs_with_spares'] += int(d > M)

    # Distribute each rank loss among the protected dead labels. A single
    # envelope for the whole graph works even when it has multiple components.
    charge = {i: [F(0)]*(1 << d) for i in labels}
    for x in masks:
        for a in menu:
            if not a or x & a:
                continue
            loss = rank[x]+size(a)-rank[x | a]
            for i in bits(a):
                charge[i][x] = max(charge[i][x], F(loss, size(a)))
        for a in menu:
            if x & a:
                continue
            loss = rank[x]+size(a)-rank[x | a]
            assert 0 <= loss <= sum(charge[i][x] for i in bits(a)) <= size(a)
            totals['reservation_covers'] += 1

    # Check the actual one-slot sends, retries and final drains, starting
    # even from service memories interrupted by an earlier redraw.
    extra, step = {}, {}
    for k in masks:
        for a in menu:
            if k & a:
                continue
            i = next((i for i in labels if not k & i and rank[a | i] > size(a)), 0)
            extra[k, a] = i
            sends = a | i
            tests = k | sends
            assert sends in menu and not k & sends
            if not i:
                assert rank[tests] == M
            for x in masks:
                post = tests & ~x
                nxt = basis[tests & x]
                step[k, a, x] = post, nxt
                exits = size(tests & x)
                assert size(k)+size(sends) == exits+size(post)
                assert size(sends)+size(tests)+size(post) == 2*size(sends)+size(post)+size(k)
                totals['slot_transitions'] += 1
    for (k, a), i in extra.items():
        if i:
            assert step[k, a, a | i] == (k, a | i)
            assert step[k, a, a] == (k | i, a)
        for x in masks:
            post, nxt = step[k, a, x]
            for _ in range(d):
                c = extra[post, nxt]
                after, live = step[post, nxt, x]
                assert size(after) == size(post)+bool(c and not x & c)
                assert size(live) == size(nxt)+bool(c & x)
                post, nxt = after, live
            assert not extra[post, nxt] and size(nxt) == rank[x]
            assert step[post, nxt, x] == (post, nxt)
            totals['constant_stretch_recoveries'] += 1

    # Marginals of an extension of the live part of the original basis.
    outside = full ^ base
    extension = []
    for x in masks:
        fixed = x & base
        a = next(a for a in menu if size(a) == rank[x]
                 and not (a & ~x or fixed & ~a))
        extension.append(a & outside)
    for s in (F(1, 5), F(2, 5), F(1, 2), F(4, 5)):
        q = 1-s
        den = s.denominator**d
        weights = [s.numerator**size(x)*(s.denominator-s.numerator)**(d-size(x))
                   for x in masks]
        assert sum(weights) == den
        Y = F(sum(weights[x]*rank[x] for x in masks), den)
        D = Y-s*M
        assert (D > 0) == (M < d) and Y < M
        theta = max(sum(weights[x]*charge[i][x] for x in masks if not x & i)/(q*den)
                    for i in labels)
        assert 0 <= theta < 1
        p = {i: F(sum(weights[x] for x in masks if extension[x] & i), den)
             for i in bits(outside)}
        assert sum(p.values()) == D and all(0 <= w <= s for w in p.values())
        for u in subsets(outside):
            assert sum(p[i] for i in bits(u)) <= rank[u]
            assert sum(v for i, v in p.items() if rank[u | i] > rank[u]) >= D-rank[u]
            totals['rank_deficits'] += 1
        last = F(0)
        for j in range(1, 33):
            miss = {i: (1-p[i]/32)**j for i in p}
            assert all(1-miss[i] <= p[i] for i in p)
            nxt = sum(rank[u]*prod(1-w if u & i else w for i, w in miss.items())
                      for u in subsets(outside))
            assert 32*last + D <= 33*nxt
            last = nxt
            totals['finite_rounds'] += 1
        assert D == 0 or 5*D < 8*last

        # Sample which outside labels to retain independently, then enumerate
        # all live masks. Each retained blocked label eventually retries.
        y = f = F(0)
        for keep in subsets(outside):
            prob = prod(p[i]/s if keep & i else 1-p[i]/s for i in p)
            w = base | keep
            y += prob*F(sum(weights[x]*rank[x & w] for x in masks), den)
            f += prob*q*size(w)
        assert f == q*Y/s and y > Y/2
        assert y >= s*M+q*last >= s*M+F(5, 8)*q*D
        assert D == 0 or y > s*M+F(5, 8)*q*D
        totals['restricted_graphs'] += 1
        if s == F(1, 2) and graph in ((7, 7), (15, 15), (7, 14, 28), (7, 7, 56, 56)):
            examples_out[','.join(map(str, graph))] = dict(rank=M, capacity=Y, theta=theta,
                                                         static_y=y, static_f=f)

        for (k, a), i in extra.items():
            c = int(bool(i))
            k1 = sum(weights[x]*size(step[k, a, x][0]) for x in masks)
            a1 = sum(weights[x]*size(step[k, a, x][1]) for x in masks)
            assert F(k1, den)-size(k) == q*c+q*size(a)-s*size(k)
            assert F(a1, den)-size(a) >= s*c+s*M-size(a)-s*(M+1)*c
            totals['fresh_drifts'] += 1


def exp_bounds(a):
    """Taylor sum through degree 25 and geometric tail for 0 <= a <= 1."""
    assert 0 <= a <= 1
    total = term = F(1)
    for k in range(1, 26):
        term *= a/k
        total += term
    return total, total+term*a/26/(1-a/27)


def survival(a):
    lo, hi = exp_bounds(a)
    return 1/hi, 1/lo


def universal_checks():
    el, eu = exp_bounds(F(1))
    assert el > F(19, 7) > F(8, 3)
    assert 8*32**32 < 3*33**32
    assert el-1/el > 2
    assert 1/el < F(5, 8)*F(3, 5)
    assert F(7, 10)*el-F(2, 5) > F(3, 2)
    assert F(8, 5)+F(8, 25) == F(48, 25) < 2
    tests = 0
    for j in range(1, 100):
        s = F(j, 100)
        q = 1-s
        z = F(5, 8)*q
        twice = q*(1/z-1+s*(1-z)+q*(1/z-1))
        assert twice <= F(8, 5)+F(8, 5)*q-2*q*q <= F(48, 25)
        held = s*(el-1)+min(F(1), q*el/2 if s <= F(1, 2) else q)
        for num in range(1, 101):
            D = q*F(num, 100)
            beta = s+q/el
            H = s+D/el
            if s <= F(2, 5):
                assert F(5, 8)*q > 1/el
                queue = (1/(F(5, 8)*q)-1)*D*beta/H
                assert queue <= F(3, 5)+s <= 1 < held
            else:
                queue = D*beta/(s*H)
                assert queue <= q/s < held
            tests += 1
    return tests


# Adjacent (rate, failure) vertices on K_{2,4} at the crossing.
# Recompute every price and bracket from the rational points.
CASES = {
    3: (141375205431, (11, 8, 83, 56), (13, 8, 1377, 728)),
    9: (108415916552, (16477, 10752, 42311, 25088), (3629, 2304, 3133, 1792)),
    10: (104401845490, (424631, 282880, 46265, 28288), (809, 512, 3133, 1792)),
    17: (77423516012, (201, 128, 215, 128), (6957, 4352, 3133, 1792)),
    18: (74668090441, (3625, 2304, 215, 128), (7373, 4608, 3133, 1792))
}


def crossings(theta):
    assert theta == F(11, 16)
    out = {}
    last = F(1)
    for b, (n, left, right) in CASES.items():
        lo, hi = F(n, 10**12), F(n+1, 10**12)
        assert 0 < lo < hi < last
        last = lo
        x, f = F(*left[:2]), F(*left[2:])
        w, g = F(*right[:2]), F(*right[2:])
        assert x < w and f/x < g/w

        def gap(a, z):
            h = 1+F(5, 8)*z
            assert x < h < w
            assert (1/z-1+a)/4 < 1
            held = 3+(3*(1-z)+a*z)/(2*(1+z))
            queue = 2+(f+(g-f)*(h-x)/(w-x))/h
            return held-queue

        # Gap decreases in z. Test the adverse endpoint in each direction.
        assert gap(lo, survival(lo)[0]) < 0 < gap(hi, survival(hi)[1])
        floor = (1+survival(hi)[0])/2*F(13, 8)/(1+theta*(1-survival(hi/2)[0]))
        floor_milli = int(1000*floor)
        assert floor_milli in range(1449, 1530)
        out[b] = dict(bracket=(lo, hi), eligible_floor=F(floor_milli, 1000),
                      chord=((x, f), (w, g)))
    return out


def main():
    totals, sample = Counter(), {}
    for graph in examples():
        rank_checks(graph, totals, sample)
    assert sample['7,7']['theta'] == F(1, 2)
    table = crossings(sample['15,15']['theta'])
    print(json.dumps(dict(status='pass', exact_counts=totals, examples=sample,
                          numeric_inequalities=universal_checks(), K24=table),
                     sort_keys=True, indent=2, default=str))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
