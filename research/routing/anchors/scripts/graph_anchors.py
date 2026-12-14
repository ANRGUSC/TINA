"""Finite queue-graph checks. Run with Python 3.9+ in this directory."""
import itertools
import json
from collections import Counter
from functools import lru_cache

# Vertices are numbered from 0, the sole source. Arc triples are (u, v, gap).
# Exit pairs are (u, gap). An exit is disabled throughout filling.
CASES = {
    "tandem": ((11, 11), ((0, 1, 2),), ((1, 2),)),
    "diamond": ((4, 3, 3, 3), ((0, 1, 1), (0, 2, 1), (1, 3, 1), (2, 3, 1)), ((3, 1),)),
    "cycle": ((6, 6, 5), ((0, 1, 1), (1, 2, 1), (2, 0, 1)), ((1, 1),)),
    "neck3": ((9, 3, 6), ((0, 1, 1), (1, 2, 1)), ((2, 2),)),
    "neck4": ((9, 4, 6), ((0, 1, 1), (1, 2, 1)), ((2, 2),)),
}


def endpoints(cap, arcs, exits):
    e = [cap[0]] + [0] * (len(cap) - 1)
    while True:
        before = e.copy()
        for u, v, h in arcs:
            e[v] = max(e[v], min(cap[v], e[u] - h))
        if e == before:
            break
    r = e.copy()
    while True:
        before = r.copy()
        for u, h in exits:
            r[u] = min(r[u], h)
        for u, v, h in arcs:
            if r[v] < cap[v]:
                r[u] = min(r[u], r[v] + h)
        if r == before:
            return tuple(e), tuple(r)


def leq(a, b):
    return all(x <= y for x, y in zip(a, b))


def audit(cap, arcs, exits):
    e, r = endpoints(cap, arcs, exits)

    def moves(q, opened):
        for u, v, h in arcs:
            if q[v] < cap[v] and q[u] > q[v] + h:
                t = list(q)
                t[u] -= 1
                t[v] += 1
                yield tuple(t)
        if opened:
            for u, h in exits:
                if q[u] > h:
                    t = list(q)
                    t[u] -= 1
                    yield tuple(t)

    # Independent finite order checks over all vectors inside the box.
    assert not any(moves(e, False)) and e[0] == cap[0]
    assert not any(moves(r, True)) and leq(r, e)
    for q in itertools.product(*(range(c + 1) for c in cap)):
        if q[0] == cap[0] and not any(moves(q, False)):
            assert leq(e, q)
        if leq(q, e) and not any(moves(q, True)):
            assert leq(q, r)

    @lru_cache(None)
    def relax(q, opened):
        # Count move sequences without identifying different interleavings.
        assert leq(q, e) and (not opened or leq(r, q))
        targets = Counter()
        for t in moves(q, opened):
            assert sum(x*x for x in t) < sum(x*x for x in q)
            targets.update(relax(t, opened))
        return targets or Counter({q: 1})

    states = Counter({(0,) * len(cap): 1})
    widths = [1]
    first_branch = None
    for n in range(1, sum(e) + 1):
        after = Counter()
        for q, paths in states.items():
            assert q[0] < cap[0]  # every offered unit through sum(E) admitted
            offered = (q[0] + 1,) + q[1:]
            for t, count in relax(offered, False).items():
                assert sum(t) == n
                after[t] += paths * count
        states = after
        widths.append(len(states))
        if len(states) > 1 and first_branch is None:
            first_branch = dict(admitted=n, vectors=sorted(states))
    assert set(states) == {e} and e[0] == cap[0]
    recovered = relax(e, True)
    assert set(recovered) == {r}
    return dict(capacity=cap, arcs=arcs, exits=exits, E=e, admitted=sum(e),
                R=r, residual=sum(r), released=sum(e)-sum(r),
                fill_schedules=states[e], recovery_schedules=recovered[r],
                stable_prefix_widths=widths, first_branch=first_branch)


def burst_witness():
    # A separate timing convention on the tandem. Offer 12 before any move.
    (c0, c1), ((_, _, h),), _ = CASES["tandem"]
    offers = 12
    x, y = min(offers, c0), 0
    before = (x, y)
    assert x == c0 and y < c1 and x > y + h
    while y < c1 and x > y + h:
        x -= 1
        y += 1
    assert (x, y) == (6, 5)
    return dict(offers=offers, refused=offers-x-y, before_relaxation=before,
                after_relaxation=(x, y))


def main():
    data = {name: audit(*spec) for name, spec in CASES.items()}
    assert data["tandem"]["E"] == (11, 9) and data["tandem"]["R"] == (4, 2)
    assert data["neck3"]["released"] == 0 and data["neck4"]["released"] == 7
    result = dict(cases=data, tandem_burst=burst_witness())
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
