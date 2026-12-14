"""Dead-time law and a strict-win comparison for two optimal held policies."""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb
import json

W = (1, 5, 5, 5, 5, 5, 5, 1)
LANES = (1, 2, 4)
DEAD = F(1, 32)
LIVE = 1 - DEAD


def chain(e, r):
    """Direct dead/live Markov recursion, including repeated refreshes."""
    law = {(0, 0): LIVE, (1, 1): DEAD}
    for _ in range(e - 1):
        new = defaultdict(F)
        for (old, k), prob in law.items():
            for d, mass in enumerate((LIVE, DEAD)):
                new[d, k + d] += prob * (r * mass + (1 - r) * (d == old))
        law = new
    return [law.get((0, k), 0) + law.get((1, k), 0) for k in range(e + 1)]


def segments(e, r):
    """Group by redraw count n, dead segments j and total dead epochs k."""
    out = [F() for _ in range(e + 1)]
    for n in range(e):
        flags = comb(e - 1, n) * r**n * (1 - r)**(e - 1 - n)
        out[0] += flags * LIVE**(n + 1)
        out[e] += flags * DEAD**(n + 1)
        for j in range(1, n + 1):
            labels = comb(n + 1, j) * DEAD**j * LIVE**(n + 1 - j)
            for k in range(j, e - n + j):
                cuts = comb(k - 1, j - 1) * comb(e - 1 - k, n - j)
                out[k] += flags * labels * F(cuts, comb(e - 1, n))
    return out


def lattice_checks():
    pairs = 0
    for e in (1, 2, 3, 4, 8, 13, 25):
        for r in (F(0), F(1, 10 * e), F(1, e), F(2, 3), F(1)):
            law = chain(e, r)
            assert law == segments(e, r) and sum(law) == 1
            assert law[0] == LIVE * (1 - r * DEAD)**(e - 1)
            assert law[e] == DEAD * (1 - r * LIVE)**(e - 1)
            assert sum(k * p for k, p in enumerate(law)) == e * DEAD
            var = sum((k - e * DEAD)**2 * p for k, p in enumerate(law))
            lags = sum((e - h) * (1 - r)**h for h in range(1, e))
            assert var == LIVE * DEAD * (e + 2 * lags)
            pairs += 1
    return pairs


def enclose(lo, hi, digits=12):
    scale = 10**digits
    i = (lo * scale).__floor__()
    j = (hi * scale).__ceil__()
    assert 0 <= j - i <= 2
    return [f"{k // scale}.{k % scale:0{digits}d}" for k in (i, j)]


def poisson(c, cap=36):
    """Rational enclosures. Normalize by the sum of unscaled Poisson weights."""
    assert 0 <= c < cap + 1
    totals = defaultdict(F)
    z = F()
    weight = F(1)
    for n in range(cap + 1):
        z += weight
        totals["atom_0"] += weight * LIVE**(n + 1)
        totals["atom_1"] += weight * DEAD**(n + 1)
        totals["cdf_half"] += weight * LIVE**(n + 1)
        for j in range(1, n + 2):
            mass = weight * comb(n + 1, j) * DEAD**j * LIVE**(n + 1 - j)
            totals["second_moment"] += mass * F(j * (j + 1), (n + 1) * (n + 2))
            if j <= n:
                cdf = F(sum(comb(n, i) for i in range(j, n + 1)), 2**n)
                density = F(n * comb(n - 1, j - 1), 2**(n - 1))
                totals["cdf_half"] += mass * cdf
                totals["density_half"] += mass * density
        weight *= c / (n + 1)
    tail = weight / (1 - c / (cap + 2))
    density_tail = weight * (cap + 1) / (1 - c / (cap + 1))
    ans = {}
    for key, s in sorted(totals.items()):
        error = density_tail if key == "density_half" else tail
        a, b = s / (z + tail), (s + error) / z
        if key == "second_moment":
            key = "variance"
            a, b = a - DEAD**2, b - DEAD**2
        ans[key] = enclose(a, b)
    return ans


def packet(i, q, x, command=None, order=LANES):
    """Replay three slots under a held command or the recency rule."""
    d = 0
    for _ in range(3):
        if command is None:
            j = i
            if q & i and q != 7:
                j = next(k for k in order if not q & k)
        else:
            j = command
        d += int(j != i or bool(q & i))
        if j == i:
            q |= j
        i = j
        order = tuple(sorted(order, key=lambda k: not (k & q)))
        q &= ~x
    return d, (i, q, order)


def isolated():
    ready = (2, 1, LANES)
    assert packet(1, 0, 6) == (1, ready)
    assert packet(2, 1, 6) == (0, ready)
    rows = []
    for x in range(1, 8):
        loss, (i, q, order) = packet(2, 1, x)
        assert loss == int(not (x & 2))
        assert i & x and packet(i, q, x, order=order)[0] == 0
        gaps = []
        for k in (2, 4):
            d, (j, u, _) = packet(k, 0, x, k)
            action = k if k & x else next(t for t in LANES if t & x)
            extra, _ = packet(j, u, x, action)
            assert d + extra == 3 * int(not (x & k))
            gaps.append(d + extra - loss)
        rows.append([x, *gaps])
    assert [sum(W[x] for x, *g in rows if g[i] < 0) for i in (0, 1)] == [0, 10]
    return rows


def swap(x):
    return (x & 1) | ((x & 2) << 1) | ((x & 4) >> 1)


def escape():
    d, (i, q, order) = packet(1, 0, 0)
    g, ready = packet(i, q, 0, order=order)
    assert (d, g, ready) == (1, 2, (4, 7, LANES))
    assert packet(4, 7, 0) == (3, ready)
    rows = []
    for x in range(1, 8):
        loss, (j, u, order) = packet(4, 7, x)
        assert loss == 1 + int(not (x & 4)) and j & x
        assert packet(j, u, x, order=order)[0] == 0
        gaps = []
        for k in (4, 2):
            d, (j, u, _) = packet(4, 7, x, k)
            action = k if k & x else next(t for t in LANES if t & x)
            extra, _ = packet(j, u, x, action)
            assert d + extra == 1 + 3 * int(not (x & k))
            assert (d < loss) == (d + extra < loss)
            gaps.append(d + extra - loss)
        rows.append([x, *gaps])
    assert [sum(W[x] for x, *g in rows if g[i] < 0) for i in (0, 1)] == [0, 10]
    return rows


def compare(e):
    """Independent optimization for unit report ages, r=1/(10E).

    Compare an exact optimizer with its mirror, first given mask BC
    at time -1, then on a different branch given a dead prefix.
    Integer weights share the denominator den**h for h more epochs.
    """
    den = 320 * e
    rows = [[w + (den - 32) * int(m == x) for x, w in enumerate(W)] for m in range(8)]

    @lru_cache(None)
    def opt(h, m, i, q):
        if h == 0:
            return 0, ()
        values = {}
        for k in LANES:
            value = 0
            for x, weight in enumerate(rows[m]):
                d, (_, u, _) = packet(i, q, x, k)
                value += weight * (d * den**(h - 1) + opt(h - 1, x, k, u)[0])
            values[k] = value
        v = min(values.values())
        actions = tuple(k for k in LANES if values[k] == v)
        if m:
            assert all(k & m for k in actions)
            if i & m:
                assert actions == (i,)
        return v, actions

    @lru_cache(None)
    def played(h, m, i, q, local, gap, mirror):
        if h == 0:
            return int(gap < 0), 0
        if not m and q == 7:
            assert opt(h, m, i, q)[1] == LANES
            k = 2 if mirror else 4
        elif mirror:
            k = swap(opt(h, swap(m), swap(i), swap(q))[1][0])
        else:
            k = opt(h, m, i, q)[1][0]
        wins = loss = 0
        for x, weight in enumerate(rows[m]):
            d, (_, u, _) = packet(i, q, x, k)
            a, b, order = local
            g, dest = packet(a, b, x, order=order)
            count, value = played(h - 1, x, k, u, dest, gap + d - g, mirror)
            wins += weight * count
            loss += weight * (d * den**(h - 1) + value)
        return wins, loss

    optimum, choices = opt(e, 6, 1, 0)
    assert choices == (2, 4)
    aligned, value = played(e, 6, 1, 0, (1, 0, LANES), 0, False)
    mirror, mirror_value = played(e, 6, 1, 0, (1, 0, LANES), 0, True)
    assert optimum == value == mirror_value
    delta = F(5 * (mirror - aligned), 32 * den**e)
    # Include the last boundary. Two drops replace three but strict wins agree.
    r = F(1, 10 * e)
    p = 1 - r
    bound = F(5, 32) * (F(10, 32) * (e - 1) * r * p**(e - 1)
                        - (1 - p**e - (e - 1) * r * p**(e - 1)))
    assert delta > 0 and delta >= bound
    ans = {"epochs": e, "bc_exact": str(delta), "bc_enclosure": enclose(delta, delta)}
    if e > 3:
        s = e - 3
        i, q = 1, 0
        for epoch, k in enumerate(LANES):
            assert k in opt(e - epoch, 0, i, q)[1]
            _, (i, q, _) = packet(i, q, 0, k)
        optimum, choices = opt(s, 0, i, q)
        assert choices == LANES and i == 4 and q == 7
        aligned, value = played(s, 0, i, q, (4, 7, LANES), 0, False)
        mirror, mirror_value = played(s, 0, i, q, (4, 7, LANES), 0, True)
        assert optimum == value == mirror_value
        prefix = DEAD * (1 - r * LIVE)**3
        delta = prefix * F(mirror - aligned, den**s)
        assert delta >= prefix * F(7, 64) * s * r > 0
        ans.update(dead_exact=str(delta), dead_enclosure=enclose(delta, delta))
    played.cache_clear()
    opt.cache_clear()
    return ans


def check():
    return {"status": "pass", "exact_lattice_checks": lattice_checks(),
            "law_enclosures": {str(c): poisson(c) for c in (F(0), F(1, 10), F(1), F(4))},
            "bc_mask_aligned_gap_mirrored_gap": isolated(),
            "dead_mask_aligned_gap_mirrored_gap": escape(),
            "optimal_unit_age_checks_c_one_tenth": [compare(e) for e in (2, 4, 8)]}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(json.dumps(check(), sort_keys=True))
