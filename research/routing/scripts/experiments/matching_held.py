"""Exact limiting held cost by successive relay sets. No LP package needed.

graph[i] has bit j set if source i can send to relay j. weights[z] is
the integer weight of the live set z. All relay marginals are positive.
The curve lists total deliveries and expected attempts per slot.
"""
from fractions import Fraction as F
from itertools import product
import json


def rank(graph, mask):
    # Augment the source assignment, keeping every earlier right vertex.
    assigned = {}
    def grow(j, seen):
        for i, row in enumerate(graph):
            if i not in seen and row >> j & 1:
                seen.add(i)
                if i not in assigned or grow(assigned[i], seen):
                    assigned[i] = j
                    return True
        return False
    for j in range(mask.bit_length()):
        if mask >> j & 1:
            grow(j, set())
    return len(assigned)


def curve(graph, weights):
    d = len(weights).bit_length()-1
    if (2**d != len(weights) or any(x < 0 for x in weights)
            or any(x < 0 or x >= 2**d for x in graph)):
        raise ValueError('invalid graph or mask weights')
    mass = sum(weights)
    p = [sum(v for z, v in enumerate(weights) if z >> j & 1) for j in range(d)]
    if not all(p):
        raise ValueError('every relay must have a positive marginal')
    prices = [1+F(mass, a) for a in p]
    ys = [(F(0), F(0))]
    allowed = 0
    for j in sorted(range(d), key=prices.__getitem__):
        allowed |= 1 << j
        y = F(sum(v*rank(graph, z & allowed) for z, v in enumerate(weights)), mass)
        y0, t0 = ys[-1]
        if y > y0:
            ys.append((y, t0+prices[j]*(y-y0)))
    return prices, ys


def optimum(graph, weights, floor):
    if floor <= 0:
        raise ValueError('positive total floor required')
    _, ys = curve(graph, weights)
    for (a, b), (x, z) in zip(ys, ys[1:]):
        if a < floor <= x:
            return (b+(z-b)*(floor-a)/(x-a))/floor
    return None


def direct(graph, weights, prices, lam):
    # Independent enumeration of every feasible command, including idle.
    masks = {0}
    for row in graph:
        old = masks.copy()
        for j in range(len(prices)):
            if row >> j & 1:
                masks |= {m | (1 << j) for m in old if not (m >> j & 1)}
    costs = {m: sum((c-lam for j, c in enumerate(prices) if m >> j & 1), F(0))
             for m in masks}
    return sum(v*min(x for m, x in costs.items() if not m & ~z)
               for z, v in enumerate(weights))/sum(weights)


def main():
    cases = 0
    skew = (3, 0, 1, 4, 0, 2, 5, 9)
    for graph in product(range(8), repeat=2):
        for law in ((1,)*8, skew, (5, 2, 1, 4, 3, 2, 1, 0)):
            prices, points = curve(graph, law)
            for lam in {F(0), F(10), *prices}:
                assert direct(graph, law, prices, lam) == min(t-lam*y for y, t in points)
                cases += 1
    assert optimum((7, 7), (1,)*8, F(5, 4)) == 3
    assert optimum((7, 7), (1,)*8, F(3, 2)) is None
    graph = (3, 6)
    prices, points = curve(graph, skew)
    print(json.dumps(dict(status='pass', exposures=cases, example=dict(
        sources=graph, mask_weights=skew, prices=prices, vertices=points,
        cost_at_one=optimum(graph, skew, F(1)))), default=str, indent=2))


if __name__ == '__main__':
    main()
