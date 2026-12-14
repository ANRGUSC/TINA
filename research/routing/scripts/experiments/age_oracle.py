"""Finite checks for shared walks and mixed-age reports. Run with python3."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
import json


def walks(edges, cap, u="s"):
    """Edge indices, including parallel arcs and repeats, up to first arrival."""
    if u == "t":
        yield ()
    elif cap:
        for i, (v, w) in enumerate(edges):
            if v == u:
                for rest in walks(edges, cap - 1, w):
                    yield (i,) + rest


def labels(edges, costs):
    """Backward relaxation. Missing entries are unreachable, never infinity - infinity."""
    d = {"t": 0}
    for _ in edges:
        for (u, v), c in zip(edges, costs):
            if v in d and (u not in d or c + d[v] < d[u]):
                d[u] = c + d[v]
    return d


def world(edges, routes, costs):
    totals = tuple(sum(costs[e] for e in route) for route in routes)
    d = labels(edges, costs)
    if not routes:
        assert "s" not in d
        return None
    assert min(totals) == d["s"]
    # Discard arcs to dead ends. No completed walk could ever traverse one.
    slack = {i: c + d[v] - d[u] for i, ((u, v), c) in enumerate(zip(edges, costs))
             if v in d}
    assert min(slack.values()) >= 0
    for p, cost in zip(routes, totals):
        assert sum(slack[i] for i in p) == cost - d["s"]
    return totals, slack


def cell(edges, weighted):
    """Compare direct enumeration with a shortest path at weighted slack prices."""
    rows = [(m, r, s) for m, (r, s) in weighted if m > 0]
    if not rows:
        return 0, set()  # No conditional risk to define.
    totals = [sum(m * c for (m, _, _), c in zip(rows, charges))
              for charges in zip(*(r for _, r, _ in rows))]
    best = min(totals)
    gap = best - sum(m * min(r) for m, r, _ in rows)
    opt = {i for i, c in enumerate(totals) if c == best}
    common = set.intersection(*({i for i, c in enumerate(r) if c == min(r)}
                                for _, r, _ in rows))
    ids = list(rows[0][2])
    price = [sum(m * s[i] for m, _, s in rows) for i in ids]
    assert labels([edges[i] for i in ids], price)["s"] == gap
    tight = [edges[i] for i in ids if all(s[i] == 0 for _, _, s in rows)]
    reaches_t = any(walks(tight, len(tight)))
    assert (gap == 0) == bool(common) == reaches_t
    if common:
        assert common == opt
    return gap, opt


def sweep():
    pool = ("sa", "sb", "st", "ab", "ba", "at", "bt")
    stats = Counter()
    for mask in product(range(2), repeat=len(pool)):
        edges = [e for e, active in zip(pool, mask) if active]
        routes = list(walks(edges, 5))  # All simple paths have at most three arcs.
        states = [world(edges, routes, c) for c in product(range(2), repeat=len(edges))]
        if not routes:
            stats["infeasible"] += len(states) ** 2
            continue
        for x, y in product(states, repeat=2):
            gap, opt = cell(edges, [(2, x), (1, y)])
            stats["positive" if gap else "zero"] += 1
            stats["ties"] += len(opt) > 1
            stats["optimal_with_repeat"] += any(len(routes[i]) > 3 for i in opt)
    assert stats["positive"] + stats["zero"] + stats["infeasible"] == 5 ** len(pool)
    assert stats == dict(positive=13244, zero=63496, infeasible=1385,
                         ties=15244, optimal_with_repeat=1680)
    return dict(stats)


def examples():
    # A common prefix, a zero cycle, three exits and a dead end.
    edges = ("sx", "xy", "yx", "xq", "qq", "xa", "xb", "xc", "at", "bt", "ct")
    routes = list(walks(edges, 7))
    xyz = [world(edges, routes, (0,) * 8 + row)
           for row in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    gap, opt = cell(edges, [(1, w) for w in xyz])
    assert gap == 1 and len(opt) == len(routes) == 9
    for i in range(3):
        assert cell(edges, [(int(j != i), w) for j, w in enumerate(xyz)])[0] == 0
    assert cell(edges, [(0, xyz[0])]) == (0, set())

    # A local price bit can split a cell without breaking a common minimizer.
    edges = ("sa", "sb", "at", "bt")
    routes = list(walks(edges, 3))
    data = [(q, z, world(edges, routes, (q, 0, z, 3 * (1 - z))))
            for q, z in product(range(2), repeat=2)]
    blind, best = cell(edges, [(1, w) for _, _, w in data])
    local = [cell(edges, [(1, w) for q, _, w in data if q == b]) for b in (0, 1)]
    proxy = [cell(edges, [(1, w) for _, z, w in data if z == b]) for b in (0, 1)]
    assert (blind, best) == (3, {0})
    assert local == [(1, {0}), (2, {0, 1})] and proxy == [(0, {0}), (0, {1})]
    # A compromise can be uniquely optimal while losing in every world.
    edges = ("st", "st", "st")
    routes = list(walks(edges, 1))
    compromise = cell(edges, [(1, world(edges, routes, row))
                              for row in ((0, 3, 1), (3, 0, 1))])
    assert compromise == (2, {2})
    return dict(pairwise_only_gap=F(gap, 3), compromise_gap=F(compromise[0], 2),
                no_bit=F(blind, 4), local_gap=F(sum(g for g, _ in local), 4),
                proxy_gap=F(sum(g for g, _ in proxy), 4))


def chains(n):
    """Index by age. Every equal adjacent sign contributes weight 3, a flip 1."""
    for z in product((0, 1), repeat=n + 1):
        yield z, 3 ** sum(x == y for x, y in zip(z, z[1:]))


def received(delay, phase):
    # Actual sample and arrival slots. Forwarding at 12, issue at 11.
    return sorted(12 - t for t in range(phase, 13, 4) if t + delay <= 11)


def independent():
    joint = Counter()
    for z, mass in chains(6):
        for age in range(2, 7):
            joint[age, z[age], z[0]] += mass
    total = (2 * 4 ** 6) ** 2
    risks = {}
    stats = Counter()
    for pb, pe in product(range(4), repeat=2):
        a, b = received(1, pb)[0], received(2, pe)[0]
        for q, r in product(range(3), repeat=2):
            bayes = plugin = tied = wrong = 0
            for g, h in product(range(2), repeat=2):
                price = [0, 0]
                for u, v in product(range(2), repeat=2):
                    m = joint[a, g, u] * joint[b, h, v]
                    price[0] += m * (2 + q + 16 * u)
                    price[1] += m * (2 + r + 16 * v)
                pick = int(q + 16 * g > r + 16 * h)  # Ties favor B.
                if (a, b, q, r, g, h) == (2, 6, 1, 0, 0, 0):
                    assert pick == 1 and [F(4 * x, total) for x in price] == [9, F(79, 8)]
                tied += price[0] == price[1]
                wrong += price[pick] > min(price)
                plugin += price[pick]
                bayes += min(price)
            risks[a, b, q, r] = F(bayes, total)
            stats["suboptimal"] += int(wrong > 0)
            stats["optimal_with_ties"] += int(not wrong and tied > 0)
            stats["unique_optimum"] += int(not wrong and not tied)
            if (a, b, q, r) == (2, 6, 1, 0):
                excess = F(plugin - bayes, total)
                assert wrong == 1 and excess == F(7, 32)
    assert len(risks) == sum(stats.values()) == 144
    assert stats == dict(suboptimal=93, optimal_with_ties=19, unique_optimum=32)
    # Check coordinatewise monotonicity with fixed queues across every schedule pair.
    for (a, b, q, r), cost in risks.items():
        for x in range(2, a + 1):
            for y in range(3, b + 1):
                assert risks[x, y, q, r] <= cost
    assert risks[2, 6, 0, 0] == 9 < risks[3, 4, 0, 0] == F(19, 2)
    assert risks[5, 6, 0, 2] == risks[4, 5, 0, 2] == 10
    return dict(plugin_cases=dict(stats), wrong_excess=excess,
                larger_mean=risks[2, 6, 0, 0], smaller_mean=risks[3, 4, 0, 0],
                both_younger_unchanged=risks[4, 5, 0, 2])


def lagged():
    # A[t] = Z[t-3], B[t] = Z[t]. Accumulate all reports from slot 0.
    schedules = [(received(3, pa), received(1, pb)) for pa, pb in ((3, 1), (0, 2))]
    ages = [[a[0], b[0]] for a, b in schedules]
    assert ages == [[5, 3], [4, 2]]
    observations = [[k + 3 for k in a] + b for a, b in schedules]
    observations.append(sorted(set(observations[0] + observations[1])))
    cells = [defaultdict(lambda: [0, 0]) for _ in observations]
    full = total = 0
    for z, m in chains(15):
        total += m
        costs = (2 + 16 * z[3], 2 + 16 * z[0])
        full += m * min(costs)
        for table, offsets in zip(cells, observations):
            row = table[tuple(z[i] for i in offsets)]
            row[0] += m * costs[0]
            row[1] += m * costs[1]
    assert total == 2 * 4 ** 15
    bayes = [F(sum(map(min, table.values())), total) for table in cells]
    marginal = []
    for table, (a, b) in zip(cells, schedules):
        spent = 0
        for h, row in table.items():
            # Own-reporter prediction conditions separately on latest A and B.
            g, k = h[0], h[len(a)]
            price_a = 10 + F(8 * (2 * g - 1), 2 ** a[0])
            price_b = 10 + F(8 * (2 * k - 1), 2 ** b[0])
            pick = int(price_b < price_a)
            assert pick == 1 - k and row[pick] > row[1 - pick]
            spent += row[pick]
        marginal.append(F(spent, total))
    assert bayes == [F(13, 2), 9, F(13, 2)] and bayes[0] == F(full, total)
    assert marginal == [F(27, 2), 11]
    return dict(ages=ages, histories=list(map(len, cells)), full=F(full, total),
                bayes=bayes[:2], marginal=marginal, retained_both=bayes[2])


if __name__ == "__main__":
    result = dict(walks=sweep(), witnesses=examples(), independent=independent(),
                  lagged=lagged())
    print(json.dumps(result, sort_keys=True, indent=2, default=str))
