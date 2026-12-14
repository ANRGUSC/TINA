"""Exact finite checks for the all-ages scaling argument.

Use the revealed window and an occupancy table over its possible completions.
Compute the limit and first derivative of each conditional Bellman row at zero
redraw probability. Replay the actual packet slots, including services during
setup. Every numerical assertion uses integers or fractions.
"""

import json
from fractions import Fraction as F
from functools import cache
from itertools import product
from typing import NamedTuple

MASKS = range(8)
LANES = (1, 2, 4)
WEIGHT = (1, 5, 5, 5, 5, 5, 5, 1)


@cache
def mass(path):
    """Path weight polynomial in r, scaled by 32 per boundary."""
    coeff = (1,)
    for z, m in zip(path, path[1:]):
        a = 32 * (z == m)
        b = WEIGHT[m] - a
        coeff = tuple(a*x + b*y for x, y in zip((*coeff, 0), (0, *coeff)))
    return coeff


def values(poly, n):
    """Leading two coefficients at order n and exact value at 1/2."""
    value = F(0)
    for x in reversed(poly):
        value = value/2 + x
    return poly[n], (poly[n+1] if n+1 < len(poly) else 0), value


def ratio(top, bottom):
    """Cancel the same leading power of r, then take the derivative."""
    x, y, z = top
    a, b, c = bottom
    return F(x, a), F(y*a - x*b, a*a), z/c


class Row(NamedTuple):
    d: F
    p: tuple

    def apply(self, v):
        return self.d + sum(prob*v[s] for s, prob in self.p)


class Choice(NamedTuple):
    frozen: Row
    derivative: Row
    half: Row


def normalized(cost, children):
    denominator = tuple(map(sum, zip(*(poly for _, poly in children))))
    n = next(i for i, x in enumerate(denominator) if x)
    scale = values(denominator, n)
    assert scale[0] > 0 and scale[2] > 0
    assert not any(cost[:n])
    d = ratio(values(cost, n), scale)
    probabilities = []
    for state, poly in children:
        assert not any(poly[:n])
        p = ratio(values(poly, n), scale)
        assert p[0] >= 0 and p[2] > 0
        probabilities.append((state, p))
    rows = []
    for t in range(3):
        row = Row(d[t], tuple((s, p[t]) for s, p in probabilities if p[t]))
        assert sum(p for _, p in row.p) == (t != 1)
        rows.append(row)
    return Choice(*rows)


@cache
def held_epoch(q, old, j, m):
    loss = -3 * (m == 0)
    for _ in range(3):
        if old != j or q & j:
            loss += 1
        else:
            q |= j
        old = j
        q &= ~m
    return loss, q


def build_held(ages):
    a = max(ages)
    # For each date since the latest complete mask, record known bits.
    reveal = tuple(sum(lane for lane, age in zip(LANES, ages) if age <= lag)
                   for lag in range(a-1, 0, -1))

    @cache
    def completions(observed):
        return tuple(product(*(tuple(x for x in MASKS if x & bits == item)
                               for bits, item in zip(reveal, observed))))

    @cache
    def extensions(z, observed):
        # Group by the next *observable* window before using the loss.
        paths = {}
        for idx, hidden in enumerate(completions(observed)):
            for m in MASKS:
                full = (*hidden, m)
                new = (full[0], tuple(x & b for x, b in zip(full[1:], reveal)))
                paths.setdefault(new, []).append(
                    (full[1:], idx, m, mass((z, *full))))
        assert len(paths) == 8
        result = []
        for (u, new), items in paths.items():
            assert tuple(x[0] for x in items) == completions(new)
            polynomial = tuple(map(sum, zip(*(x[-1] for x in items))))
            result.append((u, new, items, polynomial))
        return result

    states, start, half_start = [], [], []
    for z in MASKS:
        for observed in product(*(tuple(x for x in MASKS if x & bits == x)
                                  for bits in reveal)):
            hidden = completions(observed)
            states.append((z, observed, (0,)*len(hidden), 1))
            polys = tuple(map(sum, zip(*(mass((z, *h)) for h in hidden))))
            x, _, y = values(polys, 0)
            factor = F(WEIGHT[z], 32**a)
            start.append(factor*x)
            half_start.append(factor*y)
    assert sum(start) == sum(half_start) == 1
    index = {s: i for i, s in enumerate(states)}
    rows = []
    for z, observed, queues, old in states:
        choices = []
        for j in LANES:
            cost = [0]*(a+1)
            children = []
            for u, new, items, polynomial in extensions(z, observed):
                after = []
                for _, idx, m, coef in items:
                    d, q = held_epoch(queues[idx], old, j, m)
                    after.append(q)
                    for n, x in enumerate(coef):
                        cost[n] += x*d
                child = u, new, tuple(after), j
                if child not in index:
                    index[child] = len(states)
                    states.append(child)
                children.append((index[child], polynomial))
            choices.append(normalized(cost, children))
        rows.append(tuple(choices))

    # Even from impossible observations, every frozen branch becomes
    # consistent once the entire conflicting window is fully observed.
    clean = {i for i, (z, obs, _, _) in enumerate(states)
             if obs == tuple(z & bits for bits in reveal)}
    reached = set(range(len(rows)))
    for _ in range(a-1):
        reached = {t for s in reached for action in rows[s]
                   for t, _ in action.frozen.p}
    assert reached <= clean
    for s in clean:
        for action in rows[s]:
            assert len(action.frozen.p) == 1
            t, _ = action.frozen.p[0]
            assert t in clean and states[s][0] == states[t][0]
    return rows, start, half_start, len(rows)-len(clean)


def build_queue():
    states = [(z, 0, 1, LANES) for z in MASKS]
    start = [F(x, 32) for x in WEIGHT]
    index = {s: i for i, s in enumerate(states)}
    rows = []
    for z, initial_q, initial_lane, priority in states:
        cost, children = [0, 0], []
        for m in MASKS:
            q, i, order = initial_q, initial_lane, priority
            d = -3 * (m == 0)
            for _ in range(3):
                j = next((u for u in order if not q & u), i) if q & i else i
                if i != j or q & i:
                    d += 1
                else:
                    q |= i
                order = tuple(sorted(order, key=lambda u: not q & u))
                q &= ~m
                i = j
            child = m, q, i, order
            if child not in index:
                index[child] = len(states)
                states.append(child)
            poly = mass((z, m))
            children.append((index[child], poly))
            for n, x in enumerate(poly):
                cost[n] += x*d
        rows.append((normalized(cost, children),))
    return rows, start, start, 0


def average(start, v):
    return sum(p*x for p, x in zip(start, v))


def inspect(graph, n, held):
    rows, start, half_start, conflicting = graph
    b = half = [F(0)]*len(rows)
    for _ in range(3):
        half = [min(j.half.apply(half) for j in row) for row in rows]
    raw = average(half_start, half) + F(9, 32)
    for _ in range(n):
        b = [min(j.frozen.apply(b) for j in row) for row in rows]
    slopes = []
    for before, row in zip(b, rows):
        value, derivative = min((j.frozen.apply(b), j.derivative.apply(b))
                                for j in row)
        assert value == before
        slopes.append(derivative)
    assert average(start, b) == F(12 if held else 17, 32)
    return dict(states=len(rows), inconsistent=conflicting, freeze_steps=n,
                L=str(max(map(abs, slopes))), three_epochs_at_half=str(raw),
                initial_centered=str(average(start, b)))


def clock_checks():
    """The second-moment majorant satisfies the exact two-index identity."""
    checked = 0
    for ratio_ in (F(1, 100), F(1, 3), F(1), F(7, 2), F(100)):
        alpha = 1/(1+ratio_)
        def bound(n, j):
            return (n-j*ratio_)**2 + j*ratio_*(1+ratio_)
        for n, j in product(range(1, 17), range(1, 17)):
            assert bound(0, j) >= (j*ratio_)**2 and bound(n, 0) == n*n
            assert bound(n, j) == (alpha*bound(n, j-1)
                                   + (1-alpha)*bound(n-1, j))
            checked += 1
    return checked


def main():
    data = dict(queue=inspect(build_queue(), 3, False), held={},
                quadratic_clock_checks=clock_checks())
    for ages in ((1, 1, 1), (1, 1, 2), (1, 2, 3), (2, 2, 2)):
        details = inspect(build_held(ages), max(ages)+2, True)
        data["held"]["".join(map(str, ages))] = details
    sample = data["held"]["123"]
    for name, checks, answers in (
        ("queue", data["queue"], (64, 0, "113/32")),
        ("111", data["held"]["111"], (58, 0, "69/16")),
        ("112", data["held"]["112"], (186, 128, "153/32")),
        ("123", sample, (490, 420, "99/16")),
        ("222", data["held"]["222"], (62, 0, "199/32")),
    ):
        assert (checks["states"], checks["inconsistent"], checks["L"]) == answers, name
    assert F(sample["three_epochs_at_half"]) == F(2856989471, 1073741824)
    print(json.dumps(data, sort_keys=True, indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
