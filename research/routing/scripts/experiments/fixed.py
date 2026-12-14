"""Exhaustive fixed-word pressure oracle. Python 3.9+, no project imports."""
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product


def steps(q, cap, edges, exits=()):
    for u, v, h in edges:
        if q[u] > q[v] + h and q[v] < cap[v]:
            r = list(q)
            r[u] -= 1
            r[v] += 1
            yield tuple(r)
    for v, h in exits:
        if q[v] > h:
            r = list(q)
            r[v] -= 1
            yield tuple(r)


def offer(q, cap, i):
    if q[i] == cap[i]:
        return q  # consume this letter and continue
    r = list(q)
    r[i] += 1
    return tuple(r)


def relaxation(cap, edges, exits=()):
    @lru_cache(None)
    def settle(q):
        # Retain repeated endpoints reached by different legal move sequences.
        results = tuple(y for r in steps(q, cap, edges, exits) for y in settle(r))
        return results or (q,)
    return settle


class Words:
    def __init__(self, n, horizon):
        self.nodes = range(n)
        self.horizon = horizon
        self.word_count = sum(n**k for k in range(horizon+1))
        # Assign a dense index to each demand, in increasing total size.
        ds = [tuple(word.count(i) for i in self.nodes) for k in range(horizon+1)
              for word in combinations_with_replacement(self.nodes, k)]
        ids = {d: j for j, d in enumerate(ds)}
        self.plus, self.minus, self.outside = [], [], []
        for d in ds:
            self.plus.append([ids[tuple(a+(v == i) for v, a in enumerate(d))]
                              for i in self.nodes] if sum(d) < horizon else [])
            self.minus.append([(i, ids[tuple(a-(v == i) for v, a in enumerate(d))])
                               for i in self.nodes if d[i]])
            self.outside.append([sum(d[i] for i in self.nodes if not (mask >> i) & 1)
                                 for mask in range(1 << n)])

    def graph(self, cap, edges, stats):
        settle = relaxation(cap, edges)
        states = [q for q in product(*(range(c+1) for c in cap))
                  if not any(steps(q, cap, edges))]
        index = {q: j for j, q in enumerate(states)}
        mass = list(map(sum, states))
        full = [sum(1 << i for i in self.nodes if q[i] == cap[i]) for q in states]
        action = []
        for q in states:
            options = []
            for i in self.nodes:
                after = settle(offer(q, cap, i))
                for r in after:
                    assert all(a <= b for a, b in zip(q, r))
                    assert sum(r) == sum(q) + (q[i] < cap[i])
                options.append(tuple(index[r] for r in after))
            action.append(options)
        settle.cache_clear()

        # Maximize guaranteed final mass by choosing the next letter after
        # observing the last relaxation. The adversary chooses every legal hop.
        guaranteed = [mass]
        for choices in self.minus[1:]:
            guaranteed.append([max(min(guaranteed[rest][y] for y in options[i])
                                   for i, rest in choices) for options in action])

        stats["graphs"] += 1
        stats["stable_starts"] += len(states)
        stats["fixed_words"] += len(states) * self.word_count
        stats["start_demand_pairs"] += len(states) * len(self.plus)
        visits = 0
        for start, initial in enumerate(mass):
            # Expand every word prefix and every full relaxation, without
            # branching on the proposed inequality or merging tied schedules.
            high = [-1] * len(self.plus)
            low = [self.horizon + 1] * len(self.plus)
            certificate = low.copy()

            def visit(z, d):
                nonlocal visits
                visits += 1
                a = mass[z] - initial
                if a > high[d]:
                    high[d] = a
                if a < low[d]:
                    low[d] = a
                bound = a + self.outside[d][full[z]]
                assert bound <= 2 * a
                if bound < certificate[d]:
                    certificate[d] = bound
                if self.plus[d]:
                    for i, successors in enumerate(action[z]):
                        for y in successors:
                            visit(y, self.plus[d][i])

            visit(start, 0)
            for d, opt in enumerate(high):
                assert opt == guaranteed[d][start] - initial
                assert opt <= certificate[d] <= 2 * low[d]
                if opt and opt == 2 * low[d]:
                    stats["positive_factor_two_pairs"] += 1
                if opt > low[d]:
                    stats["pairs_with_a_gap"] += 1
        stats["executions"] += visits


def exhaustive(n, limit, horizon, min_largest=0):
    stats = Counter()
    words = Words(n, horizon)
    for cap in combinations_with_replacement(range(limit + 1), n):
        if cap[-1] < min_largest:
            continue
        arcs = [(u, v) for u in range(n) for v in range(n)
                if u != v and cap[u] > 1 and cap[v] > 0]
        # Zero encodes absence. Larger penalties than shown can never fire.
        for labels in product(*(range(cap[u]) for u, _ in arcs)):
            edges = tuple((u, v, h) for (u, v), h in zip(arcs, labels) if h)
            words.graph(cap, edges, stats)
    return dict(vertices=n, largest_capacity_range=[min_largest, limit],
                horizon=horizon, counts=stats)


def selected():
    stats = Counter()
    words = Words(4, 5)
    for cap, edges in (
        ((3,2,2,2), ((0,1,1), (0,2,1), (1,3,1), (2,3,1))),
        ((4,3,2,1), ((0,1,1), (1,2,1), (2,0,1), (0,3,2), (2,3,1))),
        ((3,3,2,2), ((0,2,1), (0,3,2), (1,2,2), (1,3,1))),
    ):
        words.graph(cap, edges, stats)
    return dict(vertices=4, horizon=words.horizon, counts=stats)


def sharp():
    cap, x = (2,1,1), (1,0,0)
    edges = ((0,1,1), (0,2,1))
    exits = ((0,1), (1,0), (2,0))
    relax, live = relaxation(cap, edges), relaxation(cap, edges, exits)
    assert live(x) == (x,)
    traces = {}
    for word in ((0,1), (1,0)):
        paths = [(x,)]
        for i in word:
            paths = [p + (r,) for p in paths for r in relax(offer(p[-1], cap, i))]
        report = []
        for p in paths:
            ends = live(p[-1])
            assert set(ends) == {x}
            report.append(dict(boundaries=p, admissions=sum(p[-1])-sum(x),
                               recovery_orders=len(ends)))
        traces["".join(map(str, word))] = report
    assert [t["admissions"] for t in traces["01"]] == [1, 2]
    assert [t["admissions"] for t in traces["10"]] == [2]
    return dict(cap=cap, edges=edges, exits=exits, traces=traces)


def delayed(m, relay=False):
    if relay:
        cap, x = (3,2) + (1,)*m, (2,1) + (0,)*m
        early = ((0,1,1),)  # always exhaust moves at the offered vertex
        edges = early + tuple((1, i, 1) for i in range(2, m+2))
    else:
        cap, x = (2,) + (1,)*m, (1,) + (0,)*m
        early = ()  # defer all transfers
        edges = tuple((0, i, 1) for i in range(1, m+1))
    assert not any(steps(x, cap, edges))
    offers = sum(cap) - sum(x)

    def first(q, allowed):
        while True:
            r = next(steps(q, cap, allowed), None)
            if r is None:
                return q
            q = r

    def burst(allowed):
        q, a = x, 0
        for _ in range(offers):
            r = offer(q, cap, 0)
            a += r != q
            if relay and r == q:
                assert not any(steps(q, cap, early)) and any(steps(q, cap, edges))
            q = first(r, allowed)
        assert sum(first(q, edges)) - sum(x) == a
        return a

    a, best = burst(early), burst(edges)
    assert a == 1 + int(relay) and best == offers
    return dict(leaves=m, offers=offers, delayed=a, immediate=best)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks")
    grid = [exhaustive(*case) for case in ((1,7,8), (2,5,8), (3,2,6), (3,3,3,3))]
    extra = selected()
    totals = Counter()
    for block in grid+[extra]:
        totals.update(block["counts"])
    print(json.dumps(dict(exhaustive=grid, selected=extra, totals=totals, sharp=sharp(),
                          delayed=[delayed(2**j) for j in range(7)],
                          downstream_delay=[delayed(2**j, True) for j in range(7)]),
                     sort_keys=True))
