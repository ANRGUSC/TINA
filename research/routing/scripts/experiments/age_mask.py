"""Rational checks for queue versus pre-slot mask prices.

No dependencies outside the Python standard library. Print JSON to stdout.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod
import json


def invariant(matrix):
    """Solve pi K = pi and check the full system including the omitted row."""
    n = len(matrix)
    assert all(sum(row) == 1 and min(row) >= 0 for row in matrix)
    a = [[matrix[i][j] - (i == j) for i in range(n)] + [Q(0)]
         for j in range(n - 1)] + [[Q(1)] * (n + 1)]
    for i in range(n):
        pivot = next(k for k in range(i, n) if a[k][i])
        a[i], a[pivot] = a[pivot], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for j in range(n):
            if i != j:
                a[j] = [u - a[j][i]*v for u, v in zip(a[j], a[i])]
    p = [row[n] for row in a]
    assert min(p) >= 0 and sum(p) == 1
    assert p == [sum(x*y for x, y in zip(p, col)) for col in zip(*matrix)]
    return p


def partition(d, m, law):
    """Fresh stretch for one quota group in reveal order, conditional on any history."""
    assert all(law[x] == law[y] for x in range(1 << d) for y in range(x)
               if x.bit_count() == y.bit_count())
    matrix = [[Q(0)] * (d+1) for _ in range(d+1)]
    for x, mass in law.items():
        threshold = next((j for j in range(1, d+1)
                          if (x & ((1 << j)-1)).bit_count() >= m), d)
        previous = 0
        for h, row in enumerate(matrix):
            count = max(min(d, m+h), threshold)
            dead = count - (x & ((1 << count)-1)).bit_count()
            assert dead >= previous
            previous = dead
            row[dead] += mass
    p = invariant(matrix)
    return matrix, p, sum(i*w for i, w in enumerate(p))


def kernel(d, facets, law, matroid=True):
    """Actual maximal-service controller, enumerating every opening and fresh mask."""
    u = (1 << d) - 1
    assert sum(law.values()) == 1 and min(law.values()) > 0
    menus = [x for x in range(u+1) if any(x & a == x for a in facets)]
    def bases(allowed):
        sets = [a for a in menus if a & allowed == a]
        rank = max(a.bit_count() for a in sets)
        return [a for a in sets if a.bit_count() == rank]
    states = [(f, a) for f in range(u+1) for a in bases(u ^ f)]
    n = len(states)
    k = [[Q(0)] * n for _ in states]
    marginals = [sum(w for x, w in law.items() if x >> i & 1) for i in range(d)]
    s = min(marginals)
    t = min(law[x | i] / (law[x] + law[x | i]) for i in (1 << j for j in range(d))
            for x in law if not x & i)
    y = sum(w * bases(x)[0].bit_count() for x, w in law.items())
    success, failure = [], []
    for row, (f, a) in zip(k, states):
        ok = bad = Q(0)
        for x, w in law.items():
            recent = seen = f | a
            retained = a & x
            first = seen & x
            for _ in range(d+1):
                failed = seen & ~x
                good = seen & x
                b = max(bases(u ^ failed), key=lambda z: (
                    (z & retained).bit_count(), (z & recent & x).bit_count(), -z))
                new = b & ~seen
                if matroid:
                    assert retained & b == retained
                    assert (b & good).bit_count() == bases(good)[0].bit_count()
                if not new:
                    break
                retained = b & x
                recent = failed | b
                seen |= new
            else:
                raise AssertionError("did not settle")
            assert not b & ~x and b.bit_count() == bases(x)[0].bit_count()
            if matroid:
                assert (good & ~first).bit_count() == b.bit_count() - bases(first)[0].bit_count()
            ok += w * (good & ~first).bit_count()
            bad += w * (failed & ~(f | a)).bit_count()
            row[states.index((failed, b))] += w
        success.append(ok)
        failure.append(bad)
    p = invariant(k)
    assert sum(w*a.bit_count() for w, (_, a) in zip(p, states)) == y
    f = sum(w*z.bit_count() for w, (z, _) in zip(p, states))
    z = sum(w*v for w, v in zip(p, failure))
    l = sum(w*v for w, v in zip(p, success))
    q = 1 - s
    total = sum(1 - v for v in marginals)
    assert f <= total and f <= q*(f+y)+z and t*z <= (1-t)*l
    if matroid:
        assert l <= q*y and s*t*f <= q*y
    return {"states": n, "redraws_checked": n * len(law), "Y": y, "f": f,
            "s": s, "t": t, "extra_live": l, "extra_dead": z,
            "premium": f/y, "all_residents": total/y,
            "matroid_bound": q/(s*t) if matroid else None}


def product_law(prob):
    return {x: prod(s if x >> i & 1 else 1-s for i, s in enumerate(prob))
            for x in range(1 << len(prob))}


def suffix():
    """One physical packet at a time. Check a full probe after each suffix recovery."""
    count = 0
    for links in range(1, 7):
        for bits in product((0, 1), repeat=links):
            def step(position):
                for j in range(position, links):
                    if bits[j] == 0:
                        return j
                return None
            for start in range(links):
                after = step(start)
                if after is None:
                    after = step(0)
                assert (after is None) == all(bits)
                if after is not None:
                    assert step(after) == after
                count += 1
    return count


def main():
    three = {x: Q(9 if x.bit_count() == 2 else 1, 32) for x in range(8)}
    pair = {j: three[j]+three[j+4] for j in range(4)}
    matrix, p, ab = partition(2, 1, pair)
    assert p == [Q(80, 176), Q(85, 176), Q(11, 176)]
    case = kernel(3, [5, 6], three)
    assert case["f"] == ab + Q(3, 8) == Q(173, 176)
    assert case["Y"] == Q(25, 16) and case["premium"] == Q(173, 275)
    case.update({"pair_kernel": matrix, "pair_invariant": p})
    fair = product_law([Q(1, 2)]*4)
    uniform = kernel(4, [x for x in range(16) if x.bit_count() == 2], fair)
    assert uniform["f"] == partition(4, 2, fair)[2] == Q(1377, 728)
    heterogeneous = kernel(4, [3, 5, 9, 6, 10, 12],
                            product_law([Q(1, 2), Q(2, 3), Q(3, 4), Q(1, 3)]))
    star = kernel(3, [1, 6], three, False)
    independent = []
    for m in (1, 2, 4, 16, 64):
        s = Q(1, 2)
        y = m*s
        premium = (1-s)/s
        assert s*y*premium == Q(m, 4)
        independent.append({"rank": m, "Y": y, "premium": premium,
                            "required_c": s*y*premium})
    correlated = []
    for d in range(2, 9):
        law = {x: Q(1, 2 << d) + Q((x.bit_count() == 1)+(x.bit_count() == d-1), 4*d)
               for x in range(1 << d)}
        assert all(sum(w for x, w in law.items() if x >> i & 1) == Q(1, 2)
                   for i in range(d))
        for k in range(d+1):
            charge = sum(min(j, k) for j in range(d))
            assert 2*charge == k*(2*d-k-1) >= k*(d-1)
        _, _, f = partition(d, 1, law)
        y = 1-law[0]
        assert f >= Q(d-1, 8)
        if d <= 4:
            assert kernel(d, [1 << i for i in range(d)], law)["f"] == f
        correlated.append({"labels": d, "Y": y, "f": f, "failure_lower": Q(d-1, 8),
                           "required_c": f/2, "premium": f/y})
    print(json.dumps({"three_relay": case, "uniform_2_4": uniform,
                      "heterogeneous_2_4": heterogeneous, "conflict_star": star,
                      "free": independent, "rank_one": correlated,
                      "suffix_checks": suffix()}, indent=2, sort_keys=True, default=str))


if __name__ == "__main__":
    main()
