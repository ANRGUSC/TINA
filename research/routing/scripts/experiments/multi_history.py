"""Check finite-age matching against exact posteriors from two successive reports.

Enumerate stationary three-relay mask paths. Each transition mixes a copy
and an independent redraw, including redraws that repeat the same mask.
The observer sees two report vectors and no redraw dates. All comparisons
are exact and concern selected live opportunities before buffer corrections.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
import json


MASKS = range(8)
BITS = (1, 2, 4)
GRAPHS = ((7, 7), (7, 4), (3, 6), (7,), (4, 2, 1), (1, 2, 7))
AGES = ((1, 3, 2), (3, 2, 2), (2, 1, 1), (2, 2, 3), (3, 3, 3))
LAWS = ((Q(1, 2), Q(1, 4)), (Q(2, 3), Q(2, 5)), (Q(1, 3), Q(1, 2)))


def assignments(rows):
    """Try every source assignment, including idling, and discard collisions."""
    offers = [[0] + [bit for bit in BITS if bit & row] for row in rows]
    choices = set()
    for action in product(*offers):
        active = [bit for bit in action if bit]
        if len(set(active)) == len(active):
            choices.add(sum(active))
    return choices


def histories(ages, s, r, counts):
    """Joint integer masses of previous report, latest report and current mask."""
    a, b = s.as_integer_ratio()
    c, d = r.as_integer_ratio()
    fresh = [a**x.bit_count() * (b-a)**(3-x.bit_count()) for x in MASKS]
    scale = d*b**3
    step = [[c*fresh[y] + (d-c)*b**3*(x == y) for y in MASKS] for x in MASKS]
    assert sum(fresh) == b**3 and all(sum(row) == scale for row in step)
    last = max(ages)+1
    total = b**3 * scale**last
    mass = defaultdict(lambda: [0]*8)
    for path in product(MASKS, repeat=last+1):
        reports = tuple(sum(path[t-age] & bit for bit, age in zip(BITS, ages))
                        for t in (last-1, last))
        weight = fresh[path[0]] * prod(step[x][y] for x, y in zip(path, path[1:]))
        mass[reports][path[-1]] += weight
        counts['paths'] += 1
    assert len(mass) == 64 and sum(map(sum, mass.values())) == total
    assert all(sum(row[x] for row in mass.values()) == fresh[x]*scale**last
               for x in MASKS)
    return mass, total, [Q(w, b**3) for w in fresh]


def greedy(ages, report, choices):
    order = sorted(zip(ages, BITS))
    live = [bit for _, bit in order if report & bit]
    dead = [bit for _, bit in reversed(order) if not report & bit]
    selected = 0
    for bit in live + dead:
        if (selected | bit) in choices:
            selected |= bit
    return selected


def prefix_law(ages, s, r, rank, fresh):
    """Evaluate the proposed formula separately from the posterior optimization."""
    known = 0
    cap = previous = s*rank[7]
    for age, bit in sorted(zip(ages, BITS)):
        known |= bit
        value = sum(p*((1-s)*rank[x & known] + s*rank[x | (7 ^ known)])
                    for x, p in enumerate(fresh))
        assert value >= previous
        if known == 7:
            assert value == previous
        cap += (1-r)**age * (value-previous)
        previous = value
    return cap


def check(rows, ages, s, r, mass, total, fresh, counts):
    choices = assignments(rows)
    rank = [max((x & a).bit_count() for a in choices) for x in MASKS]
    expected = 0
    for (old, report), weights in mass.items():
        # All actions share this history's normalizing constant.
        hits = {a: sum(w*(x & a).bit_count() for x, w in enumerate(weights))
                for a in choices}
        best = max(hits.values())
        assert hits[greedy(ages, report, choices)] == best, (rows, ages, old, report)
        expected += best
        counts['policy_history_tests'] += 1
    held = Q(expected, total)
    assert held == prefix_law(ages, s, r, rank, fresh)
    counts['laws'] += 1

    capacity = sum(p*rank[x] for x, p in enumerate(fresh))
    circuits = [c for c in MASKS if c not in choices and
                all((c ^ bit) in choices for bit in BITS if c & bit)]
    # All finite ages here are positive and every singleton is feasible.
    assert held <= capacity and (held < capacity) == bool(circuits)
    for c in circuits:
        k = c.bit_count()
        for i, j in combinations([t for t, bit in enumerate(BITS) if c & bit], 2):
            stale = 1 - (1-r)**min(ages[i], ages[j])
            assert capacity-held >= stale * s**(k-1) * (1-s)**(4-k)
            counts['circuit_witnesses'] += 1


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    counts = Counter()
    for s, r in LAWS:
        for ages in AGES:
            mass, total, fresh = histories(ages, s, r, counts)
            for rows in GRAPHS:
                check(rows, ages, s, r, mass, total, fresh, counts)
    assert counts == dict(paths=405504, policy_history_tests=5760,
                          laws=90, circuit_witnesses=150)
    print(json.dumps(dict(status='pass', counts=counts), sort_keys=True))


if __name__ == '__main__':
    main()
