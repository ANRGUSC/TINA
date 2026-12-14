#!/usr/bin/env python3
"""Independent finite checks for hard calendars and additive route-change costs."""

import json
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product


PROBS = (F(0), F(1, 8), F(1, 4), F(1, 3), F(1, 2))
MAX_K, MAX_H = 8, 10


def paths(n, q):
    f, s = q.numerator, q.denominator - q.numerator
    for tail in product((0, 1), repeat=n):
        z = (0,) + tail
        flips = sum(a != b for a, b in zip(z, tail))
        w = f**flips * s**(n-flips)
        if w:
            yield z, w


def calendar_optimum(K, free, q):
    """Full pre-slot feedback. Each child has its own optimal continuation."""
    f, m = q.numerator, q.denominator
    T = K + 1

    @lru_cache(None)
    def best(t, previous, old, queue):
        if t > T:
            return 0
        after = min(K, queue + 1)
        choices = (0, 1) if free[t-1] else (old,)
        cost = min(sum(w * best(t+1, b, a, after - (a == b))
                       for b, w in ((previous, m-f), (1-previous, f)))
                   for a in choices)
        return cost + (queue == K) * m**(T+1-t)

    return F(best(1, 0, 0, 0), m**T)


def script_drops(K, free, worlds, m):
    """Enumerate physical trajectories under the precommitted toggle script."""
    action, script = 1, []
    for allowed in free:
        action ^= allowed
        script.append(action)
    total = 0
    for z, w in worlds:
        queue = 0
        for live, port in zip(z[1:], script):
            if queue == K:
                total += w
            else:
                queue += 1
            if live == port:
                queue -= 1
    return F(total, m**len(free))


def hard():
    tested = 0
    for K in range(1, MAX_K+1):
        for q in PROBS:
            worlds = tuple(paths(K+1, q))
            for tail in product((0, 1), repeat=K):
                free = (1,) + tail       # Final date may also be free or locked.
                r = sum(free[:K])
                goal = q**r * (1-q)**(K-r)
                adaptive = calendar_optimum(K, free, q)
                advance = script_drops(K, free, worlds, q.denominator)
                assert adaptive == advance == goal, (K, q, free)
                tested += 1
    example = calendar_optimum(5, (1, 0, 0, 1, 0, 0), F(1, 4))
    return dict(max_K=MAX_K, tested=tested, K5_dates_1_4=str(example))


def observations(worlds, d, L, cut):
    """Group path weights and physical errors at each decision by visible prefix."""
    assert cut[0] == 0 and all(a <= b for a, b in zip(cut, cut[1:]))
    epochs = []
    for i, c in enumerate(cut):
        start = d + i*L
        assert c < start
        groups = defaultdict(lambda: [0, 0])
        for z, w in worlds:
            item = groups[z[:c+1]]
            item[0] += w
            item[1] += w * sum(z[start:start+L])  # Wrong slots if action 0.
        epochs.append((cut[i-1] + 1 if i else 0, groups))
    return epochs


def costs(epochs, L, C):
    """Cost of first switching to 0 vs keeping 1 with optimal continuations."""
    unit, fee = C.denominator, C.numerator
    future = {}
    for i in reversed(range(len(epochs))):
        parent_length, groups = epochs[i]
        prev = defaultdict(lambda: [0, 0])
        for key, (mass, misses) in groups.items():
            a, b = future.get(key, (0, 0))
            a += unit * misses
            b += unit * (L*mass - misses)
            change = fee * mass
            if i == 0:
                return F(a + change, unit * mass), F(b, unit * mass)
            parent = prev[key[:parent_length]]
            parent[0] += min(a, b + change)
            parent[1] += min(a + change, b)
        future = prev


def additive():
    profiles = tested = ties = 0
    for q in PROBS:
        rho = 1 - 2*q
        for d in (1, 2, 3):
            for H in range(1, MAX_H+1):
                worlds = tuple(paths(d+H-1, q))
                boundary = sum(rho**t for t in range(d, d+H))
                for L in range(1, H+1):
                    if H % L:
                        continue
                    epochs = observations(worlds, d, L, range(0, H, L))
                    profiles += 1
                    for C in sorted({F(0), F(1, 4), F(1, 2), F(1), F(2),
                                     boundary/2, boundary, boundary + F(1, 8)}):
                        switch, hold = costs(epochs, L, C)
                        assert (switch < hold) == (C < boundary), (q, d, H, L, C)
                        assert (switch == hold) == (C == boundary), (q, d, H, L, C)
                        tested += 1
                        ties += switch == hold
    return dict(max_slots=MAX_H, profiles=profiles, tested=tested, ties=ties)


def limits():
    def pair(d, cut, C):
        worlds = tuple(paths(d+len(cut)-1, F(1, 4)))
        return costs(observations(worlds, d, 1, cut), 1, C)

    def record(x, y):
        assert x[0] < x[1] and y[0] > y[1]
        return dict(fixed=list(map(str, x)), modified=list(map(str, y)))

    fixed = pair(2, (0, 1), F(7, 20))
    newer = pair(2, (0, 2), F(7, 20))
    assert pair(2, (0, 2), F(1, 3)) == (F(13, 12),)*2
    regular = pair(1, range(5), F(1, 4))
    silent = pair(1, (0,)*5, F(1, 4))
    # Negative correlation lies outside the persistent regime.
    anti = tuple(paths(3, F(3, 4)))
    short = costs(observations(anti, 2, 1, (0, 1)), 1, F(3, 20))
    long = costs(observations(anti, 2, 2, (0,)), 2, F(3, 20))
    assert short[0] < short[1] and long[0] > long[1]
    # Only switching at the first decision suppresses all later reports.
    return dict(newer=record(fixed, newer),
                selective=record(regular, (silent[0], regular[1])),
                negative=dict(L1=list(map(str, short)), L2=list(map(str, long))))


if __name__ == "__main__":
    print(json.dumps(dict(q=list(map(str, PROBS)), calendar=hard(),
                          additive=additive(), limits=limits()), sort_keys=True, indent=2))
