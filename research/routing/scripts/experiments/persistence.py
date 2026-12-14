"""Whole-interval certificates for two three-slot epochs, one-slot setup.

The only variable is the mask copy probability p in [0,1]. A fixed policy
contributes a polynomial, even if choices use all the delivered bits.
We never interpolate an optimal value across parameter settings.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product
import json
from math import comb, factorial, gcd
from operator import add

import relay_hold as relay


def queue_endpoints():
    """Every fixed queue-only rule has affine cost in the mask-pair law."""
    masks = relay.MASKS
    for copy in (0, 1):
        pairs = {(i, j): relay.redraw(i) * (32 * int(i == j) if copy else relay.redraw(j))
                 for i, j in product(masks, repeat=2)}
        assert sum(pairs.values()) == 1024
        best = relay.solve_slot_queue(pairs, 3, 1, lambda row: -row[relay.Y])
        residual = relay.solve_slot_queue(
            pairs, 3, 1, lambda row: (2 * row[relay.T] - 5 * row[relay.Y], -row[relay.Y]))
        simple = relay.weighted(
            pairs, {xy: relay.replay(xy, 3, 1, relay.local(False)) for xy in pairs})
        # A common ratio witness switches on the first five offers and
        # sends only in the sixth. Its chosen exit works half the time.
        one = relay.weighted(pairs, {
            xy: relay.replay(xy, 3, 1, lambda q, old, t, it=iter([1, 0, 1, 0, 1, 1]): next(it))
            for xy in pairs})
        assert one[relay.Y] == 1024 and one[relay.T] == 2560
        assert 2 * residual[relay.T] == 5 * residual[relay.Y] > 0
        assert best[relay.Y] == simple[relay.Y] == 4928 + 480 * copy
        assert simple[relay.T] == 14192 + 560 * copy


def times_linear(v, a, b):
    """Multiply sum v[k] p^k (1-p)^(n-k) by a(1-p)+bp."""
    return tuple(a*x + b*y for x, y in zip((*v, 0), (0, *v)))


def aggregate():
    """Joint polynomial masses by old transcript, new bits, and data masks."""
    cells = defaultdict(lambda: defaultdict(lambda: defaultdict(lambda: [0]*5)))
    total = [0]*5
    for z, u, v, x, y in product(relay.MASKS, repeat=5):
        # At epoch 0, all of z, AB of u and A of v have arrived.
        # At epoch 1, add C of u, B of v and A of x.
        root, update = (z, u & 3, v & 1), (u & 4) | (v & 2) | (x & 1)
        coeff = (relay.redraw(z),)
        for old, new in ((z, u), (u, v), (v, x), (x, y)):
            coeff = times_linear(coeff, relay.redraw(new), 32 * int(old == new))
        dest = cells[root][update][x, y]
        for i, w in enumerate(coeff):
            dest[i] += w
            total[i] += w
    assert total == [32**5 * comb(4, i) for i in range(5)]
    assert len(cells) == 64 and all(len(updates) == 8 for updates in cells.values())
    return cells


def payoffs():
    """Held action and data mask determine both physical metrics."""
    table = {(i, j): {xy: relay.counts(xy, 3, 1, (i, j))
                      for xy in product(relay.MASKS, repeat=2)}
             for i, j in product(relay.LANES, repeat=2)}

    def leaf(dist, i, j):
        y, t = [0]*5, [0]*5
        for xy, coeff in dist.items():
            row = table[i, j][xy]
            for k, w in enumerate(coeff):
                y[k] += w * row[relay.Y]
                t[k] += w * row[relay.T]
        return y, t

    return [[[[leaf(dist, i, j) for j in relay.LANES] for _, dist in sorted(updates.items())]
             for i in relay.LANES] for _, updates in sorted(aggregate().items())]


def normalize(v):
    # Standard Bernstein coefficients times the common n! denominator.
    n = len(v) - 1
    return tuple(x * factorial(i) * factorial(n-i) for i, x in enumerate(v))


def prices(data, objective):
    def score(y, t):
        if objective == "drops":
            v = [-z for z in y]
        elif objective == "ratio_floor":
            v = [2*a - 5*b for a, b in zip(t, y)]
        else:
            assert objective == "ratio_rule"
            # Clear the differential rule's strictly positive denominator.
            v = [a-b for a, b in zip(times_linear(t, 4928, 5408),
                                      times_linear(y, 14192, 14752))]
        return normalize(v)

    # For drops compare -Y_remote with -Y_queue. For the other objectives
    # the reference has already been subtracted in each leaf.
    constant = (0,) * (6 if objective == "ratio_rule" else 5)
    if objective == "drops":
        constant = normalize(times_linear(
            [comb(3, i) * (32**5 // 1024) for i in range(4)], 4928, 5408))
    return constant, [[[[score(y, t) for y, t in cell] for cell in branch]
                       for branch in root] for root in data]


def bounds(offset, roots):
    """Lower each coefficient separately. Also price one real policy."""
    low, feasible = list(offset), list(offset)
    for root in roots:
        branches = []
        for branch in root:
            lower = tuple(map(sum, zip(*(tuple(map(min, zip(*cell))) for cell in branch))))
            witness = tuple(map(sum, zip(*(min(cell, key=sum) for cell in branch))))
            branches.append((lower, witness))
        low = list(map(add, low, map(min, zip(*(v[0] for v in branches)))))
        feasible = list(map(add, feasible, min((v[1] for v in branches), key=sum)))
    assert all(a <= b for a, b in zip(low, feasible))
    return low, feasible


def halves(v):
    """de Casteljau subdivision at 1/2, clearing a common factor 2^n."""
    left, right = [], []
    while v:
        scale = 1 << (len(v)-1)
        left.append(v[0]*scale)
        right.append(v[-1]*scale)
        v = tuple(map(add, v, v[1:]))
    return tuple(left), tuple(reversed(right))


def bisect(offset, roots):
    # Coefficients are often repeated across transcripts.
    parts = {v: halves(v) for root in roots for branch in root for cell in branch for v in cell}
    for side in (0, 1):
        yield halves(offset)[side], [[[[parts[v][side] for v in cell] for cell in branch]
                                       for branch in root] for root in roots]


def polynomial(v, lo, hi):
    """Primitive coefficients in increasing powers of the original p."""
    n = len(v)-1
    powers = [Fraction(0)]*(n+1)
    for k, weight in enumerate(v):
        # (hi-lo)^n times the local Bernstein expansion.
        for i in range(k+1):
            for j in range(n-k+1):
                powers[i+j] += (weight * comb(n,k) * comb(k,i) * (-lo)**(k-i)
                                * comb(n-k,j) * hi**(n-k-j) * (-1)**j)
    scale = max(x.denominator for x in powers)  # dyadic
    assert all((x*scale).denominator == 1 for x in powers)
    nums = [int(scale*x) for x in powers]
    div = gcd(*nums)
    while nums[-1] == 0:
        nums.pop()
    return [x//div for x in nums]


def isolate(offset, roots, lo=Fraction(0), hi=Fraction(1), depth=0):
    low, high = bounds(offset, roots)
    if min(low) >= 0 and low[0] > 0 and low[-1] > 0:
        return [(lo, hi, 1)]
    if max(high) <= 0 and high[0] < 0 and high[-1] < 0:
        return [(lo, hi, -1)]
    # One feasible policy simultaneously attains every lower coefficient.
    # Strictly decreasing coefficients imply strictly negative derivative.
    if low == high and low[0] > 0 > low[-1] and all(a > b for a, b in zip(low, low[1:])):
        return [(lo, hi, polynomial(low, lo, hi))]
    assert depth < 20, (lo, hi, low, high)
    mid = (lo+hi)/2
    out = []
    for (c, tree), a, b in zip(bisect(offset, roots), (lo, mid), (mid, hi)):
        out.extend(isolate(c, tree, a, b, depth+1))
    return out


def sign_at(poly, p):
    return sum(w * p**i for i, w in enumerate(poly))


def certify(data, objective):
    pieces = isolate(*prices(data, objective))
    root, = [i for i, (_, _, v) in enumerate(pieces) if isinstance(v, list)]
    assert pieces[0][0] == 0 and pieces[-1][1] == 1
    assert all(a[1] == b[0] for a, b in zip(pieces, pieces[1:]))
    assert all(v == 1 for _, _, v in pieces[:root])
    assert all(v == -1 for _, _, v in pieces[root+1:])
    lo, hi, poly = pieces[root]
    for _ in range(40):
        mid = (lo+hi)/2
        if sign_at(poly, mid) > 0:
            lo = mid
        else:
            hi = mid
    assert sign_at(poly, lo) > 0 >= sign_at(poly, hi)
    return {"positive_then_negative": [[str(a), str(b), v] for a, b, v in pieces],
            "root_interval": [str(lo), str(hi)], "coefficients": poly}


def compact_policy(z, ab, a, update):
    """First a partial mask from each of epochs -3,-2,-1. Then C,B,A bits."""
    if a:
        row = "ABABABABA"
    elif ab:
        row = "BCABACABA"
    elif z:
        row = "CBABACABA"
    else:
        row = "ACABACABA"
    return row[0], row[update + 1]


def universal_held(data):
    """One drop minimizer on [1/2,1]. Its pooled ratio beats 5/2 on [3/4,1].

    The dictionary prints the actual contingent rule. Each row is indexed
    by the three visible historical masks (unknown bits zeroed). The first
    character is the initial route, the other eight address updates 0..7.
    """
    def key(pair):
        y, t = pair
        return -sum(halves(normalize(y))[1]), sum(halves(normalize(t))[1])

    def branch(row):
        js = [min(relay.LANES, key=lambda j: key(cell[j])) for cell in row]
        choices = [cell[j] for cell, j in zip(row, js)]
        return [tuple(map(sum, zip(*col))) for col in zip(*choices)], js

    table, totals = {}, []
    for root, record in zip(data, product(range(8), range(4), range(2)), strict=True):
        priced = [branch(row) for row in root]
        i = min(relay.LANES, key=lambda j: key(priced[j][0]))
        (y, t), js = priced[i]
        table["".join(map(str, record))] = "".join("ABC"[k] for k in [i, *js])
        for update, j in enumerate(js):
            assert compact_policy(*record, update) == ("ABC"[i], "ABC"[j])
        totals.append((y, t))
    y, t = [tuple(map(sum, zip(*col))) for col in zip(*totals)]
    assert min(y) > 0
    # Cross-check the compact 4-row policy on the named packet ledger
    # and on the separately assembled channel at both nontrivial test points.
    for p in (Fraction(1, 2), Fraction(31, 32)):
        mass, _, cells = relay.channel(p)
        # Convert a transcript to the bit layout used by aggregate().
        totals = [0, 0]
        for h, updates in cells.items():
            z = h[0] + 2*h[1] + 4*h[2]
            ab = h[3] + 2*h[4]
            for new, pair_weights in updates.items():
                routes = compact_policy(z, ab, h[5], 4*new[0]+2*new[1]+new[2])
                action = tuple("ABC".index(k) for k in routes)
                for pair, w in pair_weights.items():
                    row = relay.replay(pair, 3, 1, action)
                    totals[0] += w*row[relay.Y]
                    totals[1] += w*row[relay.T]
        for coeff, amount in zip((y, t), totals):
            assert sum(w*p**k*(1-p)**(4-k) for k, w in enumerate(coeff)) * mass == 32**5 * amount
    offset, roots = prices(data, "drops")
    constant, right = tuple(bisect(offset, roots))[1]
    lower, _ = bounds(constant, right)
    assert list(map(add, constant, halves(normalize([-v for v in y]))[1])) == lower
    residual = normalize([2*a-5*b for a, b in zip(t, y)])
    assert max(halves(halves(residual)[1])[1]) < 0
    return {"actions": table, "deliveries": y, "attempts": t,
            "basis": "p^i (1-p)^(4-i), divide by 32^5"}


def main():
    queue_endpoints()
    data = payoffs()
    answer = {name: certify(data, name) for name in ("drops", "ratio_floor", "ratio_rule")}
    checks = {
        "drops": [371631, -212990, -167144, -25842, 1577],
        "ratio_floor": [4782, -4267, -3816, -667],
        "ratio_rule": [4112499, -5962587, -6721773, -1473985, -70250],
    }
    for name, poly in checks.items():
        assert answer[name]["coefficients"] == poly
    assert Fraction(3,4) < Fraction(answer["drops"]["root_interval"][0])
    answer["one_policy"] = universal_held(data)
    print(json.dumps(answer, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
