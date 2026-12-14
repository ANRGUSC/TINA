"""Exact rare-redraw controls. No solver imports or floating point."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
import json
from math import gcd

W = (1, 5, 5, 5, 5, 5, 5, 1)
M, L = range(8), range(3)
START = (0, 0, (0, 1, 2))


@cache
def epoch(state, z, command=None):
    """Try three offers. None means per-slot recency."""
    q, i, order = state
    drops = 0
    for _ in L:
        j = command
        if j is None:
            j = (next((k for k in order if not (q >> k & 1)), i)
                 if q >> i & 1 else i)
        if j != i or q >> j & 1:
            drops += 1
        else:
            q |= 1 << j
        if command is None:
            order = tuple(sorted(order, key=lambda k: -(q >> k & 1)))
        q &= ~z
        i = j
    return drops, (q, i, order)


def run(z, commands, state=START):
    trace = []
    for j in commands:
        d, state = epoch(state, z, j)
        trace.append(d)
    return trace, state


def controls():
    frozen = []
    for z in M:
        h = min(sum(run(z, a)[0]) for a in product(L, repeat=3))
        q = sum(run(z, (None,) * 3)[0])
        frozen.append((h, q))
    assert [sum(w * d for w, d in zip(W, col)) for col in zip(*frozen)] == [21, 26]
    first, full = run(0, L)
    second, end = run(0, L, full)
    assert full[0] == end[0] == 7 and first + second == [2] * 3 + [3] * 3
    for i in L:
        assert [epoch((7, i, START[2]), 1, j)[0] for j in L] == [1, 3, 3]
    rows = {}
    for z in (0, 2, 4, 6):
        mixed = (0, 1, 1 if z & 2 else 2)
        unit = (0, 1, 2) if z == 0 else (0,) + (1 if z & 2 else 2,) * 2
        rows[z] = [run(z, a)[0] for a in (mixed, unit, (None,) * 3)]
    means = [F(sum(W[z] * sum(row[k]) for z, row in rows.items()), 16)
             for k in L]
    assert means == [F(61, 16), F(51, 16), F(26, 16)]
    return dict(frozen_held_queue=frozen, dead_twice=first + second,
                mixed_unit_queue=rows, conditional_means=list(map(str, means)))


def scaled(E):
    """c=1/8. Integer masses carry all compatible hidden masks and queues."""
    s = 32 * 8 * E

    def k(u, v):
        return W[v] + (s - 32) * (u == v)

    def branch(n, i, masses):
        factor = gcd(*masses.values())
        belief = tuple(sorted((u, v, q, w // factor)
                              for (u, v, q), w in masses.items()))
        return factor * held(n, i, belief)

    @cache
    def held(n, i, belief):
        costs = []
        for j in L:
            reports = defaultdict(lambda: defaultdict(int))
            immediate = 0
            for u, v, q, w in belief:
                for x in M:
                    mass = w * k(v, x)
                    d, (new, _, _) = epoch((q, i, START[2]), x, j)
                    immediate += mass * d
                    if n > 1:
                        reports[u & 4, v & 2, x & 1][v, x, new] += mass
            costs.append(immediate * s**(n - 1) +
                         sum(branch(n - 1, j, r) for r in reports.values()))
        return min(costs)

    initial = defaultdict(lambda: defaultdict(int))
    for z, u, v in product(M, repeat=3):
        initial[z, u & 3, v & 1][u, v, 0] += W[z] * k(z, u) * k(u, v)
    r = F(sum(branch(E, 0, b) for b in initial.values()), 32 * s**(E + 2))

    @cache
    def recency(n, state, z):
        d, new = epoch(state, z)
        if n == 1:
            return d
        return d * s**(n - 1) + sum(k(z, x) * recency(n - 1, new, x) for x in M)

    q = F(sum(W[z] * recency(E, START, z) for z in M), 32 * s**(E - 1))
    target = {3: F(-571426807, 89060441849856),
              4: F(1844374646488693, 576460752303423488)}
    assert r - q == target[E]
    return dict(p=str(1 - F(1, 8 * E)), R=str(r), Q=str(q), D=str(r - q))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(json.dumps(dict(status="pass", **controls(),
                          scaled={e: scaled(e) for e in (3, 4)}), sort_keys=True))
