"""Exact labelled bounds and queue policies for a correlated three-relay draw.

The schedule recursion maximizes over every string, including all idles,
repetitions, and switches. No imported optimizer or schedule compression.
"""

import json
from collections import Counter
from fractions import Fraction as Q
from functools import cache

A, B, C = 1, 2, 4
AB, ABC = A | B, A | B | C
MASKS = range(8)
WEIGHT = [9 if m.bit_count() == 2 else 1 for m in MASKS]
MENU = (0, A, B, C, A | C, B | C)
X, D = (0, AB), (AB, C)
PRICE = 2
COST = Q(3, 160)

# Rows under A/B interchange. The first two columns are 2640 V for
# b = 2,3,4 and 15360 V for b = 10. The last two give u,w with
# 3840 V = u + w/b for b = 5 through 9. V(empty, empty) = 0.
BIAS = {
    (0, 0): (0, 0, 0, 0),
    (0, A): (945, 4191, 795, 2550),
    (0, AB): (-375, -3489, -1125, 2550),
    (0, C): (2589, 15591, 3999, -1026),
    (0, A | C): (4905, 27231, 6555, 2550),
    (0, ABC): (4905, 27231, 6555, 2550),
    (A, 0): (-1575, -6985, -1325, -4250),
    (A, B): (273, 4191, 1563, -5130),
    (A, C): (273, 3951, 1443, -4602),
    (A, B | C): (1065, 8799, 2715, -5130),
    (AB, 0): (-10815, -62865, -15765, 150),
    (AB, C): (-6855, -39681, -10005, 150),
    (C, 0): (-4315, -25985, -6665, 1710),
    (C, A): (-3015, -18849, -4965, 2550),
    (C, AB): (-3015, -18849, -4965, 2550),
    (A | C, 0): (-10815, -61665, -15165, -2490),
    (A | C, B): (-6855, -37281, -8805, -5130),
    (ABC, 0): (-14775, -86049, -21525, 150)
}


def swap(m):
    return (m & C) | ((m & A) << 1) | ((m & B) >> 1)


def mass(f, live):
    return sum(WEIGHT[m] for m in MASKS if (f | live) & m == live)


def expected_holds(f, live, b):
    """List the proposed tight schedules. The independent recursion counts all ties."""
    if (f, live) == X:
        return [(A,) * b, (B,) * b]
    if not ((f | live) & C):
        return []
    sends = live & C
    if f & AB == AB:
        opener = 0 if b == 10 and live == C else sends
        return [(opener,) + (sends,) * (b - 1)]
    if not (live & AB):
        return []
    opener_wait = b >= 5 and (f & AB).bit_count() == 1
    return [(sends if opener_wait else sends | i,) + (sends | i,) * (b - 1)
            for i in (A, B) if live & i]


def certificate(b):
    assert 2 <= b <= 10
    if b <= 4:
        col, scale, gain = 0, 2640, Q(377, 176)
    elif b <= 9:
        col, scale, gain = None, 3840 * b, Q(587 * b - 170, 256 * b)
    else:
        col, scale, gain = 1, 15360, Q(11403, 5120)
    v = {}
    for (f, live), values in BIAS.items():
        v[f, live] = v[swap(f), swap(live)] = values[col] if col is not None else b * values[2] + values[3]
    assert set(v) == {(f, live) for f in MASKS for live in MASKS if not f & live}
    assert sum(WEIGHT) == 32 and scale % b == 0
    unit = scale * 32
    slot = unit * PRICE // b
    probe, minimum, following = {}, {}, {}
    strings = ties = 0

    def replay(x, plan):
        f, live = x
        assert len(plan) == b and all(a in MENU and not a & ~live for a in plan)
        value = slot * sum(a.bit_count() for a in plan) - unit * f.bit_count()
        for m, w in enumerate(WEIGHT):
            seen = f
            for a in plan:
                seen |= a
                if seen & ~m != f:
                    break
            value += w * v[seen & ~m, seen & m]
        return gain + Q(v[x], scale) - Q(value, unit)

    for x, bias in v.items():
        f, live = x
        choices = tuple(a for a in MENU if not a & ~live)
        strings += len(choices) ** b
        for i in (A, B, C):
            if (f | live) & i:
                continue
            d, u = (f | i, live), (f, live | i)
            average = Q(mass(*d) * v[d] + mass(*u) * v[u], mass(*x))
            probe[x, i] = (bias - average) / scale
            assert probe[x, i] >= 0

        @cache
        def best_two(seen, left):
            # Unconditional masses of fresh masks reach the next slot only
            # on agreement. Copy payments accrue even after a disagreement.
            if not left:
                return [(mass(f, seen) * v[f, seen], 1)]
            scores = Counter()
            for a in choices:
                tested = f | seen | a
                add = slot * a.bit_count()
                for m, w in enumerate(WEIGHT):
                    if left != b and (f | seen) & m != seen:
                        continue
                    if tested & ~m != f:
                        add += w * v[tested & ~m, tested & m]
                for score, count in best_two(seen | a, left - 1):
                    scores[add + score] += count
            # Shifting a suffix by the prefix score preserves its order.
            return sorted(scores.items(), reverse=True)[:2]

        top = best_two(0, b)
        gaps = [gain + Q(bias, scale) + f.bit_count() - Q(score, unit) for score, _ in top]
        minimum[x] = gaps[0]
        following[x] = min((d for d in gaps if d > 0), default=None)
        assert min(gaps) >= 0
        patterns = expected_holds(f, live, b)
        assert len(set(patterns)) == len(patterns)
        assert len(patterns) == (top[0][1] if not gaps[0] else 0)
        assert all(replay(x, plan) == 0 for plan in patterns)
        assert patterns or any(y == x and z == 0 for (y, i), z in probe.items())
        ties += len(patterns)
        if b <= 9 and x != X:
            assert all((f | plan[0]) & C for plan in patterns)

    assert probe[X, C] == Q(7, 10)
    for i, j in ((A, B), (B, A)):
        assert minimum[0, i] == Q(1, 2)
        assert probe[(0, i), C] == probe[(i, j), C] == 0
        assert probe[(0, i), j] == (Q(83, 220) if b <= 4 else Q(3, 20) + Q(1, b))
    if b <= 9:
        assert replay(D, (0,) + (C,) * (b - 1)) == Q(2, b) - Q(7, 32)
    if b == 10:
        possible = [x for x in v if x[0] & C == 0 and x[1] & AB == 0]
        assert [x for x in possible if not minimum[x]] == [D]
        assert min(following[x] for x in possible) == following[D] == COST
        assert replay(D, (C,) * b) == COST
        assert following[X] == Q(5, 32)
    least = min(d for d in following.values() if d is not None)
    return dict(states=len(v), probes=len(probe), schedules=strings, tight_holds=ties,
                support=gain, min_positive_hold_slack=least, switch=following[X],
                recheck=probe[(0, A), B], test_C=probe[X, C], singleton=minimum[0, A])


def queue(b):
    """Three settled counts of A/B failures. C always tests itself or receives a send."""
    prior = [Q(80, 176), Q(85, 176), Q(11, 176)] if b <= 4 else [
        Q(155, 256), Q(85, 256), Q(16, 256)]
    assert sum(prior) == 1
    law = []
    for h in range(3):
        counts = [0, 0, 0]
        for m, w in enumerate(WEIGHT):
            # The first single test can be either relay by symmetry. On
            # failure the other is tried in slot two. Two simultaneous
            # opening tests always leave both outcomes known.
            single = h == 0 or (h == 1 and b >= 5)
            k = 0 if single and m & A else (AB & ~m).bit_count()
            counts[k] += w
        law.append([Q(c, 32) for c in counts])
    assert [sum(u * p for u, p in zip(prior, column)) for column in zip(*law)] == prior
    success = Q(mass(0, C), 32)
    y = success + 1 - prior[2] - (prior[1] / b if b >= 5 else 0)
    f = 1 - success + prior[1] + 2 * prior[2]
    return dict(stationary=prior, deliveries=y, failures=f, support=PRICE * y - f)


def check_charge():
    # 7 < exp(2) < 8. Sum through degree 4 = 7. From degree 5
    # successive terms have ratio at most 1/3.
    partial, term = Q(1), Q(1)
    for k in range(1, 5):
        term *= Q(2, k)
        partial += term
    assert partial == 7 and partial + term * Q(2, 5) / (1 - Q(1, 3)) < 8
    enter, silent, trigger = Q(mass(0, AB), 32), Q(mass(0, A), 32), Q(WEIGHT[C], 32)
    assert (enter, silent, trigger) == (Q(10, 32), Q(5, 8), Q(1, 32))
    early = Q(7, 10) / 8
    late = min(Q(5, 32), silent * Q(1, 4)) * (1 - Q(3, 7))
    assert min(early, late) * enter > COST
    return dict(early_lower=early, late_lower=late, per_trigger=COST,
                gap=COST * trigger)


def price_at_ten():
    """A labelled policy. Verify its transition row for each of the 16 holds,
    compress to (zero, one, two AB failures), and price a common floor.
    """
    b = 10
    holds = {(x, p) for f in MASKS for live in MASKS if not f & live
             for x in [(f, live)] for p in expected_holds(f, live, b)}
    assert len(holds) == 16
    for (f, live), plan in holds:
        for m in MASKS:
            seen = f
            for action in plan:
                seen |= action
                if seen & ~m != f:
                    break
            assert seen & AB
            if not seen & AB & m:
                seen |= AB  # look for service on the remaining label
            if (seen & ~m, seen & m) != X:
                seen |= C
            child = seen & ~m, seen & m
            assert expected_holds(*child, b)
            assert (child == X) == ((f, live) == D and m & AB == AB)
            assert (child == D) == (m == C)
            # Group transitions depend only on the number of opening tests.
            first = (f | plan[0]) & AB
            expected = 0 if first.bit_count() == 1 and first & m else (AB & ~m).bit_count()
            assert first.bit_count() == (2 if f & AB == AB else 1)
            assert (child[0] & AB).bit_count() == expected

    base = queue(b)
    trigger = Q(WEIGHT[C], 32)
    y = base["deliveries"] - trigger * (Q(1, b) + Q(WEIGHT[ABC], 32))
    f = base["failures"] - trigger * Q(WEIGHT[AB], 32)
    assert (y, f, 2*y - f) == (Q(7809, 5120), Q(843, 1024), Q(11403, 5120))
    labelled = 2 + f/y
    floor_bound = 2 + (2*y - base["support"])/y
    exact = 2 + base["failures"]/base["deliveries"]
    assert (labelled, floor_bound, exact) == (Q(6611, 2603), Q(348, 137), Q(664, 261))
    assert floor_bound - labelled == Q(1, 2603)
    return dict(floor=y, labelled_price=labelled, queue_price_at_least=floor_bound,
                higher_floor=base["deliveries"], higher_floor_queue_price=exact)



def main():
    result = {}
    for b in range(2, 11):
        cert = certificate(b)
        policy = queue(b)
        result[b] = dict(labelled=cert, queue=policy)
        gap = cert["support"] - policy["support"]
        if b == 10:
            result[b]["charge"] = check_charge()
            result[b]["price"] = price_at_ten()
            assert gap == result[b]["charge"]["gap"] == Q(3, 5120)
        else:
            assert not gap
    print(json.dumps(result, default=str, sort_keys=True))


if __name__ == '__main__':
    main()
