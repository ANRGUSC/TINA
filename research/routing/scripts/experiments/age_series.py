"""Exact checks for route commitments, buffer sweeps and occupancy information."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
import json
from math import prod

HALF = F(1, 2)


def vectors(n):
    return product((0, 1), repeat=n)


def sweep(queue, mask, send=1):
    """Visit the entrance first. A blocked transfer leaves its sender full."""
    q = list(queue)
    admitted = send * mask[0] * (1 - q[0])
    q[0] += admitted
    for j in range(1, len(q)):
        moved = q[j - 1] * mask[j] * (1 - q[j])
        q[j - 1] -= moved
        q[j] += moved
    delivered = q[-1] * mask[-1]
    q[-1] -= delivered
    return tuple(q), admitted, delivered


def sweep_tests():
    # Exhaust arbitrary sends over one constant stretch with arbitrary initial load.
    trials = 0
    for m in range(1, 5):
        for mask, start in product(vectors(m + 1), vectors(m)):
            for sends in vectors(6):
                q, used, out = start, 0, 0
                for send in sends:
                    q, accepted, delivered = sweep(q, mask, send)
                    used += accepted
                    out += delivered
                    assert sum(start) + used == sum(q) + out
                assert abs(used - sum(sends) * prod(mask)) <= m
                if all(mask):
                    assert not any(q)
                trials += 1
    return trials


def after_epoch(q, x, b):
    admitted = 0
    for _ in range(b):
        q, a, _ = sweep(q, x)
        admitted += a
    return q, admitted


def fixed_horizon(m, b, epochs, r, independent=False):
    """Exact law of a saturated single path. All m+1 links fair."""
    states = list(vectors(m + 1))
    history = {(x, (0,) * m): F(1, len(states)) for x in states}
    total = 0
    for n in range(epochs):
        new = defaultdict(F)
        for (x, q), w in history.items():
            t, a = after_epoch(q, x, b)
            total += w * a
            if n + 1 == epochs:
                continue
            for y in states:
                if independent:
                    p = prod((1 - r) * (i == j) + r / 2 for i, j in zip(x, y))
                else:
                    p = (1 - r) * (x == y) + r / len(states)
                new[y, t] += w * p
        history = new
    return total / (epochs * b)


def check_fixed():
    # Two sweeps suffice to stabilize one or two relays in constant weather.
    examples = {}
    for m in (1, 2):
        for q, x in product(vectors(m), vectors(m + 1)):
            t, _ = after_epoch(q, x, 2)
            assert after_epoch(t, x, 1) == (t, prod(x))
        for independent in (False, True):
            label = ('independent' if independent else 'common') + f'_{m}_relays'
            examples[label] = fixed_horizon(m, 2, 4, HALF, independent)
    for r, b, epochs in product((F(1, 3), HALF, F(1)), (2, 3), (1, 2, 4, 9)):
        x, bonus = F(1, 4), F(1, 4)
        for _ in range(1, epochs):
            bonus += r * HALF * (HALF - x)
            x = (1 - r) * x + r * (1 + x) / 4
        assert fixed_horizon(1, b, epochs, r) == F(1, 4) + bonus / (epochs * b)
    return examples


def best(cells):
    return sum(max(row) for row in cells.values())


def mixed_age():
    # Enumerate the joint law by redrawing masks. One fast bit, three slow.
    # In the intervening gap P(no reset)=4/9 and P(fast stays silent)=2/3.
    full, newest, separate = (defaultdict(lambda: [F(), F()]) for _ in range(3))
    total = 0
    for old, middle, x in product(vectors(4), repeat=3):
        y = (middle[0], *old[1:])
        # No draw, some draws but silent, and a visible change. By symmetry
        # the observed fast-bit trajectory matters only through silence.
        # For any visible change the slow final bits are fresh independent.
        now = HALF * (middle == x) + HALF / 16
        independent = prod((z * (a == b) + (1 - z) / 2)
                           for z, a, b in zip((HALF, *([F(2, 9)] * 3)), y, x))
        for silent, w in (
            (True, F(4, 9) * (old == middle)),
            (True, F(2, 9) * (old[0] == middle[0]) / 8),
            (False, F(5, 9) / 16 - F(2, 9) * (old[0] == middle[0]) / 8),
        ):
            prob = w * now / 16
            total += prob
            for j in (0, 1):
                gain = x[2 * j] * x[2 * j + 1]
                full[y, silent][j] += prob * gain
                newest[y][j] += prob * gain
        for j in (0, 1):
            # Each y occurs 16 times over the old and middle pair.
            separate[y][j] += independent * x[2*j] * x[2*j+1] / 256
    assert total == 1
    assert (best(full), best(newest), best(separate)) == (
        F(187, 576), F(371, 1152), F(61, 192))
    return dict(common=best(full), latest_only=best(newest), independent=best(separate))


def occupancy(u, v):
    # First sweep on both paths gives the most that occupancy can reveal
    # during a fresh constant stretch. Compare every conditional best response.
    a = u * (1 - v)
    theta = a / (v + a)
    prior = {q: prod(theta if i else 1 - theta for i in q) for q in vectors(2)}
    law = defaultdict(F)
    value = 0
    for q in vectors(2):
        cells = defaultdict(lambda: [F(), F()])
        for x in vectors(4):
            p = prod(s if bit else 1 - s for bit, s in zip(x, (u, v, u, v)))
            end = tuple(sweep((q[i],), x[2*i:2*i+2])[0][0] for i in (0, 1))
            law[end] += p * prior[q]
            for i in (0, 1):
                cells[end][i] += p * x[2*i] * x[2*i+1]
        for t, row in cells.items():
            # Empty first, then among empties prefer the previously full.
            i = max((0, 1), key=lambda j: (1 - t[j], q[j]))
            assert row[i] == max(row)
        assert best(cells) == (u * v * (2 - v) if any(q) else u * v * (1 + a))
        value += prior[q] * best(cells)
    assert law == prior
    assert value == u * v * (2 - v - (1 - theta)**2 * (1 - u) * (1 - v))
    assert u * v < value < 1 - (1 - u * v)**2
    return value


def shared_graph(b):
    """Reachable simultaneous buffer states and rewards on the 16 masks."""
    masks = list(vectors(4))
    states = [(0,) * len(masks)]
    edges = []
    for j, q in enumerate(states):
        for i, k in product((0, 2), (1, 3)):
            end, rewards = [], []
            for bit, x in zip(q, masks):
                t = (bit,)
                out = 0
                for _ in range(b):
                    t, _, h = sweep(t, (x[i], x[k]))
                    out += h
                end.append(t[0])
                rewards.append(out)
            end = tuple(end)
            if end not in states:
                states.append(end)
            edges.append((j, states.index(end), tuple(rewards)))
    assert len(states) == 11
    assert max(sum(g) for _, _, g in edges) == 4*b + 1
    return len(states), edges


def cycle_rate(n, edges, weights, b):
    """Best closed walk up to n steps contains a best simple cycle."""
    arcs = [(j, k, sum(g * w for g, w in zip(score, weights)))
            for j, k, score in edges]
    best = F()
    for start in range(n):
        value = {start: 0}
        for t in range(1, n + 1):
            nxt = {}
            for j, k, gain in arcs:
                if j in value:
                    nxt[k] = max(nxt.get(k, 0), value[j] + gain)
            if start in nxt:
                best = max(best, F(nxt[start], b * t * sum(weights)))
            value = nxt
    return best


def shared_relay():
    # Two parallel arcs on each side of one physical relay.
    rates = {}
    for b in (2, 3, 7):
        delivered = 0
        for x in vectors(4):
            q = (0,)
            for cycle in (0, 1):
                start = q
                for i in (0, 1):
                    for _ in range(b):
                        q, _, out = sweep(q, x[2*i:2*i+2])
                        if cycle:
                            delivered += out
                if cycle:
                    assert start == q
        assert F(delivered, 32*b) == F(1, 4) + F(1, 16*b)
        n, edges = shared_graph(b)
        blind = cycle_rate(n, edges, [1] * 16, b)
        assert blind == F(delivered, 32*b)
        for z in (F(1, 100), F(1, 8*b+1), HALF, F(1)):
            mixed = sum(cycle_rate(n, edges,
                         [z.denominator - z.numerator + 16*z.numerator*(i == j)
                          for i in range(16)], b) for j in range(16)) / 16
            gain = (1-z) / (16*b)
            assert mixed == (1-z)/4 + 9*z/16 + gain/2 + max(F(0), gain-z/2)/2
            if z == HALF:
                rates[str(b)] = dict(blind=blind, common_half=mixed)
    return rates


@cache
def expressions(lo, hi):
    """All ordered binary series and parallel expressions on consecutive edges."""
    if lo + 1 == hi:
        return ((1 << lo, (1 << lo,), ()),)
    out = []
    for k in range(lo + 1, hi):
        for (l, paths_l, bad_l), (r, paths_r, bad_r) in product(
                expressions(lo, k), expressions(k, hi)):
            out.append((l | r, tuple(x | y for x in paths_l for y in paths_r),
                        bad_l + bad_r))
            out.append((l | r, paths_l + paths_r, bad_l + bad_r + ((l, r),)))
    return tuple(out)


def ttsp():
    cases, gaps = 0, 0
    for n in range(1, 6):
        for _, paths, forks in expressions(0, n):
            # In every observation cell, intersect all winning-action sets.
            winners = [sum(1 << j for j, path in enumerate(paths) if path & x == path)
                       for x in range(1 << n)]
            for stale in range(1 << n):
                joint = {}
                for x, win in enumerate(winners):
                    if win:
                        obs = x & ~stale
                        joint[obs] = joint.get(obs, win) & win
                loss = 0 in joint.values()
                assert loss == any(bool(l & stale and r & stale) for l, r in forks)
                cases += 1
                gaps += loss
    return dict(cases=cases, gaps=gaps)


def main():
    for u, v in product((F(1, 3), HALF, F(3, 4)), repeat=2):
        occupancy(u, v)
    live = F(sum(int(x & 3 == 3 or x & 12 == 12) for x in range(16)), 16)
    assert live == F(7, 16)
    assert occupancy(HALF, HALF) == F(25, 72)
    print(json.dumps(dict(
        sweep_trials=sweep_tests(), exact_horizons=check_fixed(),
        held_mixed=mixed_age(), live=live, queue_only=occupancy(HALF, HALF),
        shared_relay=shared_relay(), series_parallel=ttsp()),
        indent=2, default=str, sort_keys=True))


if __name__ == "__main__":
    main()
