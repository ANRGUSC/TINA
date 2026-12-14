#!/usr/bin/env python3
"""Exact finite policy search with explicit offers, service attempts and drain."""

import json
from fractions import Fraction
from functools import lru_cache
from itertools import product


def worlds(T):
    # Bit i in the world code is Z_i. Bit 0 is always zero.
    for bits in product((0, 1), repeat=T):
        z = (0,) + bits
        code = sum(b << i for i, b in enumerate(z))
        mass = 3 ** sum(a == b for a, b in zip(z, bits))
        yield code, mass, z


def packet(K, q, action, live):
    q += q < K                          # Offer first. A full queue drops it.
    attempt = int(action != 2)          # 2 is idle.
    delivered = int(action == live)     # Both failure and idle retain the head.
    return q - delivered, attempt, delivered


def simulate(K, paths, decide):
    attempts = delivered = 0
    for code, mass, z in paths:
        q = previous = 0
        for t, live in enumerate(z[1:], 1):
            a = decide(t, code, previous)
            q, tried, hit = packet(K, q, a, live)
            attempts += mass * tried
            delivered += mass * hit
            if tried:
                previous = a if hit else 1 - a
        attempts += mass * q           # Reliable drain. One attempt per packet.
        delivered += mass * q
    return attempts, delivered


def outcomes(K, paths, radix, visible=-1):
    """Rows index worlds. Columns are complete base-radix action words."""
    rows = {}
    for code, w, z in paths:
        row = []

        def extend(t, q, a, d):
            if t == len(z):
                row.append(((a + q) * w, (d + q) * w))
                return
            for port in range(radix):
                r, tried, hit = packet(K, q, port, z[t])
                extend(t + 1, r, a + tried, d + hit)

        extend(1, 0, 0, 0)
        # Bits outside visible are hidden at every decision. Sum them early.
        key = code & visible
        if key in rows:
            row = [(a + x, d + y) for (a, d), (x, y) in zip(rows[key], row)]
        rows[key] = row
    return rows


def optimizer(rows, radix, num, den):
    """Minimize den * total_attempts - num * total_deliveries.

    Given nested observation masks, sum over indistinguishable worlds before
    choosing each action. Earlier actions index columns, never observations.
    Suffix tables can be reused when comparing different cutoff profiles.
    """
    @lru_cache(None)
    def solve(masks):
        if not masks:
            return rows
        groups = {}
        for code, row in solve(masks[1:]).items():
            groups.setdefault(code & masks[0], []).append(row)
        result = {}
        for key, group in groups.items():
            out = []
            for i, cells in enumerate(zip(*group)):
                a = d = 0
                for x, y in cells:
                    a += x
                    d += y
                cost = den * a - num * d
                if i % radix == 0 or cost < best or (cost == best and d > chosen[1]):
                    best, chosen = cost, (a, d)
                if i % radix == radix - 1:
                    out.append(chosen)
            result[key] = out
        return result
    return solve


def optimize_ratio(rows, masks):
    # Repeated exact linear optimizations. Every non-final iterate decreases.
    # Start with the feasible all-zero script. Prefer more deliveries on ties.
    rate = Fraction(sum(row[0][0] for row in rows.values()),
                    sum(row[0][1] for row in rows.values()))
    while True:
        solve = optimizer(rows, 2, rate.numerator, rate.denominator)
        a, d = solve(masks)[0][0]
        solve.cache_clear()
        if a == rate * d:
            return rate, d
        assert a < rate * d and d > 0
        rate = Fraction(a, d)


def profiles(T, past=()):
    if len(past) == T:
        yield past
    else:
        for c in range(past[-1] if past else 0, len(past) + 1):
            yield from profiles(T, past + (c,))


def prefix(cutoffs):
    return tuple((2 << c) - 1 for c in cutoffs)


def sample(cutoffs):
    mask = 1
    result = []
    for c in cutoffs:
        mask |= 1 << c
        result.append(mask)
    return tuple(result)


def sweep(limit):
    counts, greedy_gap, age_gap = [], None, None
    strict_drops = strict_pooled = 0
    for T in range(1, limit + 1):
        paths = tuple(worlds(T))
        assert sum(w for _, w, _ in paths) == 4 ** T
        offers = T * 4 ** T
        cuts = list(profiles(T))
        counts.append(len(cuts))
        for K in range(1, T + 1):
            ack_a, ack_d = simulate(K, paths, lambda t, code, prev: prev)
            drop = optimizer(outcomes(K, paths, 3), 3, 1, 0)
            active = optimizer(outcomes(K, paths, 2), 2, ack_a, ack_d)
            for c in cuts:
                masks = prefix(c)
                _, d = drop(masks)[0][0]
                a1, d1 = active(masks)[0][0]
                blind = [t for t, j in enumerate(c, 1) if j < t - 1]
                assert d <= ack_d and a1 * ack_d >= ack_a * d1, (T, K, c)
                assert (d < ack_d) == (T >= K + 2 and any(t < T for t in blind)), (T, K, c)
                strict_drops += d < ack_d
                strict_pooled += a1 * ack_d > ack_a * d1
                assert (a1 * ack_d > ack_a * d1) == bool(blind), (T, K, c)
                if greedy_gap is None:
                    _, gd = simulate(K, paths, lambda t, code, prev: (code >> c[t-1]) & 1)
                    if gd < d:
                        greedy_gap = dict(T=T, K=K, cutoff=c,
                            greedy=str(Fraction(offers - gd, 4**T)),
                            optimum=str(Fraction(offers - d, 4**T)))
                if age_gap is None:
                    _, sd = drop(sample(c))[0][0]
                    assert sd <= d
                    if sd < d:
                        age_gap = dict(T=T, K=K, cutoff=c,
                            samples=str(Fraction(offers - sd, 4**T)),
                            prefix=str(Fraction(offers - d, 4**T)))
            drop.cache_clear()
            active.cache_clear()
    return dict(profiles_by_T=counts, tested=sum(t*n for t, n in enumerate(counts, 1)),
                strict_drops=strict_drops, strict_pooled=strict_pooled,
                first_greedy_gap=greedy_gap, first_equal_age_gap=age_gap)


def check_witnesses(sweep_result):
    # The first greedy gap is attained by an open-loop script.
    _, d = simulate(2, worlds(3), lambda t, code, prev: int(t == 2))
    assert sweep_result["first_greedy_gap"] == dict(
        T=3, K=2, cutoff=(0, 0, 0), greedy="3/16", optimum=str(3 - Fraction(d, 4**3)))
    # Equal-age reports. A prefix can tell whether Z1 = 1 and Z2 = 0.
    def policy(t, code, prev):
        z2 = (code >> 2) & 1
        return (0, 0, z2, int((code & 6) != 2), z2)[t-1]

    _, pd = simulate(2, worlds(5), policy)
    _, sd = simulate(2, worlds(5), lambda t, code, prev: (
        0, 0, (code >> 2) & 1, 1, (code >> 2) & 1)[t-1])
    assert sweep_result["first_equal_age_gap"] == dict(
        T=5, K=2, cutoff=(0, 0, 2, 2, 2), samples=str(5 - Fraction(sd, 4**5)),
        prefix=str(5 - Fraction(pd, 4**5)))


def mixed():
    T, K = 8, 2
    paths = tuple(worlds(T))
    masks = tuple(1 | sum(1 << i for phase, delay in ((0, 2), (1, 4))
                          for i in range(phase, t-delay+1, 4) if i > 0)
                  for t in range(1, T+1))
    c = tuple(m.bit_length()-1 for m in masks)
    assert masks == (1, 1, 1, 1, 3, 19, 19, 19)
    def drops(d):
        return str(Fraction(T * 4**T - d, 4**T))

    a, d = simulate(K, paths, lambda t, code, prev: prev)
    ga, gd = simulate(K, paths, lambda t, code, prev: (code >> c[t-1]) & 1)
    result = dict(T=T, K=K, cutoffs=c, sample_masks=masks, prefix_masks=prefix(c),
                  ack=dict(drops=drops(d), pooled=str(Fraction(a, d))),
                  greedy=dict(drops=drops(gd), pooled=str(Fraction(ga, gd))))
    def script(t, code, prev):
        return int(t == 5) if t <= 5 else (code >> 4) & 1

    sa, sd = simulate(K, paths, script)
    result["drop_script"] = dict(drops=drops(sd), pooled=str(Fraction(sa, sd)))
    visible = prefix(c)[-1]
    drop = optimizer(outcomes(K, paths, 3, visible), 3, 1, 0)
    active = outcomes(K, paths, 2, visible)
    for name, schedule in (("samples", masks), ("prefix", prefix(c))):
        _, deliveries = drop(schedule)[0][0]
        rate, max_d_at_rate = optimize_ratio(active, schedule)
        assert sd == deliveries and rate == Fraction(ga, gd)
        assert max_d_at_rate == gd < sd
        result[name] = dict(drops=drops(deliveries), pooled=str(rate),
                            drops_at_best_pooled=drops(max_d_at_rate))
    return result


if __name__ == "__main__":
    tests = sweep(6)
    check_witnesses(tests)
    print(json.dumps(dict(sweep=tests, mixed=mixed()), sort_keys=True, indent=2))
