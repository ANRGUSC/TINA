"""Exact finite control with reports, receipts or occupancy. Print JSON to stdout."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json
from math import gcd, prod


def solve(routes, facets, ages, mode, E, b=2, r=Q(1, 2)):
    """Fair random edges, reliable edges denoted by None, one relay per route.

    Compute maximal opportunities, then best deliveries among their optimizers.
    Separately maximize deliveries and minimize attempts at this maximum.
    """
    held = mode in ("reports", "ack", "admission")
    assert held or mode in ("live", "queue")
    assert E >= 1 and b >= 2 and 0 < r < 1 and min(ages) >= 0
    m = 1 << len(ages)
    masks = range(m)
    h = max(ages) if held else 0
    labels = (1 << len(routes)) - 1
    menu = [a for a in range(labels + 1) if any(a & f == a for f in facets)]
    den = m * r.denominator
    kernel = [[r.numerator + (x == y) * (den - m*r.numerator) for y in masks]
              for x in masks]
    assert all(sum(row) == den for row in kernel)
    entry, exit_ok = [[sum(1 << i for i, route in enumerate(routes)
                            if route[j] is None or x >> route[j] & 1)
                       for x in masks] for j in range(2)]
    width = b if held else 1

    @cache
    def sweep(x, q, a):
        value = width * (entry[x] & exit_ok[x] & a).bit_count()
        admissions = attempts = exits = 0
        obs = []
        old = q.bit_count()
        for _ in range(width):
            new = a & entry[x] & ~q
            active = q | new
            out = active & exit_ok[x]
            q = active & ~exit_ok[x]
            admissions += new.bit_count()
            attempts += a.bit_count() + active.bit_count()
            exits += out.bit_count()
            if mode == "ack":
                obs.append(out)
            elif mode == "admission":
                obs.append(new)
        assert old + admissions == exits + q.bit_count()
        # Reserve the final drain attempt on admission, releasing it upon exit.
        cost = attempts + q.bit_count() - old
        return q, tuple(obs), value, admissions, cost

    # At older dates store only bits still awaiting a delayed report.
    known = [sum(1 << i for i, d in enumerate(ages) if d <= k)
             for k in range(h+1)]

    def trim(path):
        return tuple(x & ~known[h-j] for j, x in enumerate(path[:-1])) + path[-1:]

    @cache
    def advance(path, y):
        nxt = path[1:] + (y,)
        if not held:
            return nxt, y if mode == "live" else None
        report = sum(nxt[h-d] & (1 << i) for i, d in enumerate(ages))
        return trim(nxt), report

    def average(t, groups):
        totals = [0]*4
        for hist in groups.values():
            divisor = gcd(*hist.values())
            key = tuple((p, q, w // divisor) for (p, q), w in sorted(hist.items()))
            for j, v in enumerate(optimize(t, key)):
                totals[j] += divisor * v
        return totals

    @cache
    def optimize(t, belief):
        next_slot = t + width
        another = next_slot < b*E
        boundary = next_slot % b == 0
        scale = den ** (E-1-t//b)
        best_opp = best_adm = None
        for a in menu:
            groups = defaultdict(Counter)
            hits = admitted = cost = 0
            for path, q, w in belief:
                x = path[-1]
                q1, obs, v, n, c = sweep(x, q, a)
                hits += w*v
                admitted += w*n
                cost += w*c
                if not another:
                    continue
                if not held:
                    obs = q1
                if boundary:
                    for y, p in enumerate(kernel[x]):
                        nxt, report = advance(path, y)
                        groups[obs, report][nxt, q1] += w*p
                else:
                    groups[obs][path, q1] += w
            fo, fa, fd, fc = average(next_slot, groups)
            op = (scale*hits + fo, scale*admitted + fa)
            ad = (scale*admitted + fd, -scale*cost + fc)
            if best_opp is None or op > best_opp:
                best_opp = op
            if best_adm is None or ad > best_adm:
                best_adm = ad
        return best_opp + best_adm

    init = defaultdict(Counter)
    for path in product(masks, repeat=h+1):
        w = prod(kernel[x][y] for x, y in zip(path, path[1:]))
        if held:
            key = tuple(x & known[h-j] for j, x in enumerate(path))
        else:
            key = path[-1] if mode == "live" else None
        init[key][trim(path), 0] += w
    assert sum(sum(hist.values()) for hist in init.values()) == m * den**h
    counts = average(0, init)
    scale = m * den**(h+E-1) * b*E
    o, a, d, neg = [Q(x, scale) for x in counts]
    assert a <= d and 0 <= o and -neg >= 2*d
    assert abs(d-o) <= len(routes) * (1+(E-1)*r)/(b*E)
    optimize.cache_clear()
    advance.cache_clear()
    sweep.cache_clear()
    return dict(opportunities=o, deliveries_at_best_opportunities=a, deliveries=d,
                price_at_best_deliveries=-neg/d if d else None)


SINGLE = ([(None, 0)], [1])
PAIR = ([(None, 0), (None, 1)], [1, 2])
STAR = ([(None, 0), (None, 1), (None, 2)], [1, 6])
SERIES = ([(0, 1)], [1])
PARALLEL = ([(0, 1), (2, 3)], [1, 2])
MODES = ("reports", "ack", "admission", "queue", "live")


def pair_brute(receipts):
    """Uncompressed four-date paths, pair of ages (1, 2), two epochs of two slots."""
    by_initial = defaultdict(list)
    for u, v, x, y in product(range(4), repeat=4):
        weight = prod(1+4*(l == k) for l, k in ((u, v), (v, x), (x, y)))
        by_initial[u, v & 1].append((v & 2, x, y, weight))

    def total(paths, first):
        groups = defaultdict(lambda: [0]*3)
        for older, x, y, w in paths:
            key = (older, x & 1, (x & first) if receipts else 0)
            full = first & ~x
            # Count admissions directly. The occupancy after slot one in the
            # first epoch is also the occupancy at the start of epoch two.
            for second in range(3):
                got = bool(first) + bool(first & x)
                got += bool(second & ~full) + bool(second & y)
                groups[key][second] += w * got
        return sum(max(v) for v in groups.values())
    return Q(sum(max(total(p, a) for a in range(3)) for p in by_initial.values()),
             4 * 8**3 * 4)


def scan_checks():
    """Two probes and a single occupancy sample for random entrances."""
    successes = [0]*4
    checks = 0
    for prev in range(4):
        payoffs = defaultdict(lambda: [0]*3)
        for entry, exit_ok in product(range(4), repeat=2):
            def update(q, action):
                return (q | (action & entry)) & ~exit_ok
            q = update(update(prev, 1), 2)
            assert q == (prev | entry) & ~exit_ok
            for action in range(3):
                assert update(q, action) == q
                payoffs[q][action] += (action & entry & exit_ok).bit_count()
                checks += 1
        for q, row in payoffs.items():
            empty = 3 ^ q
            choice = (prev & empty) or empty
            chosen = choice & -choice
            assert row[chosen] == max(row)
            successes[prev] += row[chosen]
    assert successes == [5, 6, 6, 6]
    weights = [Q(4, 9), Q(2, 9), Q(2, 9), Q(1, 9)]
    value = sum(p*n for p, n in zip(weights, successes))/16
    assert value == Q(25, 72)
    return dict(frozen_checks=checks, conditional=[Q(i, 16) for i in successes],
                stationary=value)


def experiment(graph, ages, E=2):
    rows = {mode: solve(*graph, ages, mode, E) for mode in MODES}
    cap = solve(*graph, tuple(min(a, 1) for a in ages), "reports", 1)["opportunities"]
    for field in ("opportunities", "deliveries"):
        for mode in ("ack", "admission"):
            assert rows["reports"][field] <= rows[mode][field] <= rows["live"][field]
            assert rows[mode]["opportunities"] <= cap
        assert rows["queue"][field] <= rows["live"][field]
    return dict(ages=ages, E=E, modes=rows, unit_delay_bound=cap)


def main():
    cases = {
        "single": experiment(SINGLE, (2,), 1),
        "pair_01": experiment(PAIR, (0, 1)),
        "pair_11": experiment(PAIR, (1, 1)),
        "pair_12": experiment(PAIR, (1, 2)),
        "pair_22": experiment(PAIR, (2, 2)),
        "star_022": experiment(STAR, (0, 2, 2)),
        "star_111": experiment(STAR, (1, 1, 1)),
        "series": experiment(SERIES, (2, 2), 4),
        "parallel": experiment(PARALLEL, (2, 2, 2, 2)),
        "parallel_longer": experiment(PARALLEL, (2, 2, 2, 2), 3),
    }

    def column(case, key):
        return tuple(cases[case]["modes"][m][key] for m in MODES)
    data = "deliveries"
    opp = "opportunities"
    assert column("single", data) == (Q(3, 4),)*5
    ph, _, _, pq, _ = column("single", "price_at_best_deliveries")
    fee = (ph-pq)*Q(3, 4)
    assert (ph, pq, fee) == (3, Q(8, 3), Q(1, 4))
    assert column("pair_01", opp) == (Q(3, 4),)*3 + (Q(21, 32), Q(3, 4))
    assert column("pair_01", data) == (Q(111, 128),)*3 + (Q(57, 64), Q(115, 128))
    assert column("pair_01", "deliveries_at_best_opportunities")[0] == Q(53, 64)
    assert column("pair_11", opp)[0] == column("pair_12", opp)[0] == Q(5, 8)
    assert column("pair_12", data)[0] == pair_brute(False) == Q(205, 256)
    assert column("pair_12", data)[1] == pair_brute(True) == column("pair_11", data)[0] == Q(13, 16)
    assert column("pair_22", opp)[:2] == (Q(9, 16), Q(19, 32))
    assert column("star_022", opp) == (Q(33, 32), Q(2141, 2048), Q(2141, 2048),
                                       Q(137, 128), Q(9, 8))
    assert column("star_111", opp)[1] == Q(33, 32) < Q(17, 16)
    assert column("series", data) == (Q(2475, 8192),)*5
    assert column("parallel", opp) == (Q(19, 64), Q(41, 128), Q(41, 128),
                                       Q(149, 512), Q(7, 16))
    assert column("parallel", data) == (Q(1685, 4096), Q(7, 16), Q(7, 16),
                                        Q(453, 1024), Q(1151, 2048))
    assert column("parallel_longer", data)[:4] == (
        Q(78061, 196608), Q(2647, 6144), Q(5267, 12288), Q(6939, 16384))
    witness_fee = (Q(5443, 1536) - Q(286, 93))*Q(5, 2)
    assert witness_fee == Q(111505, 95232)
    print(json.dumps(dict(r=Q(1, 2), b=2, cases=cases, single_break_even=fee,
                          mixed_sufficient_fee_boundary=witness_fee, scan=scan_checks()),
                     default=str, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
