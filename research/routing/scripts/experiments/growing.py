"""Check the growing-age comparison for all label orders.

Use all eight masks, a complete initial mask at -d, ordinary dated
observations throughout monitoring, and a physical three-slot replay.
No numerical limits are inferred from these finite checks.
"""

import json
from fractions import Fraction as F
from itertools import combinations, permutations, product

A = 1
LANES = (1, 2, 4)
ORDERS = tuple(permutations(LANES))
MASKS = range(8)
W = (1, 5, 5, 5, 5, 5, 5, 1)


def length(ages, order):
    a, b, d = ages
    i, _, k = order
    return (2*a + b + F(3, 8)*(b-a)*(i != A)
            + F(11, 32)*(d-b)*(k == A))


def propose(z, seen, changed, order):
    if changed:
        i, j, k = order
        return i if seen & i else j if seen & j else k
    if z & A:
        return A
    return next((lane for lane in order if lane & z), order[2])


def miss(lane, mask):
    return int(mask != 0 and not mask & lane)


def check_information():
    count = 0
    for order in ORDERS:
        i, j, k = order
        totals = [0]*4
        for z, phase in product(MASKS, range(4)):
            visible = sum(order[:phase])
            lower = forced = candidate = 0
            for bits in MASKS:
                if bits & ~visible:
                    continue
                scores = {lane: sum(W[m]*miss(lane, m) for m in MASKS
                                    if m & visible == bits)
                          for lane in LANES}
                seen = bits | (z & ~visible)
                action = propose(z, seen, seen != z, order)
                lower += min(scores.values())
                forced += scores[A] if seen == z and z & A else min(scores.values())
                candidate += scores[action]
            baseline = (15, 5, 0, 0)[phase]
            extra = (0, 10*int(bool(z & A and i != A and z & i)),
                     5*int(bool(z & A and k == A and z & (i|j))), 0)[phase]
            assert lower == baseline
            assert candidate == forced == baseline + extra
            totals[phase] += W[z]*extra
            count += 1
        assert totals == [0, 60*(i != A), 55*(k == A), 0]
    return count


def replay(masks, actions):
    q, route, cost = 0, A, 0
    for m, j in zip(masks, actions, strict=True):
        cost -= 3*(not m)
        for _ in range(3):
            if route != j or q & j:
                cost += 1
            else:
                q |= j
            route = j
            q &= ~m
    return cost


def check_storage(E):
    count = 0
    for t, z, m in product(range(E), MASKS, MASKS):
        masks = (z,)*t + (m,)*(E-t)
        for actions in product(LANES, repeat=E):
            lost = replay(masks, actions)
            assert lost >= 3*sum(miss(j, m) for j in actions[t:])-6
            count += 1
    return count


def trace(E, ages, order, dates, values):
    """The controller receives reports only. The checker also sees flags."""
    d = ages[2]
    z = values[0]
    path = []
    start = -d
    for m, end in zip(values, (*dates, E), strict=True):
        path.extend([m]*(end-start))
        start = end
    # At t=0 all reports already received during monitoring are retained.
    changed = any((path[u] ^ z) & lane for lag, lane in zip(ages, order)
                  for u in range(d-lag+1))
    actual = []
    errors = 0
    lookback = max(ages[1], ages[order.index(A)])
    for t in range(E):
        seen = sum(path[t+d-lag] & lane for lag, lane in zip(ages, order))
        changed = changed or seen != z
        choice = propose(z, seen, changed, order)
        actual.append(LANES[t] if not z and t < 3 else choice)
        if miss(choice, path[t+d]):
            assert any(t-lookback < s <= t for s in dates)
            errors += 1
    lost = replay(path[d:], actual)
    if not dates:
        assert lost == (-3 if not z else int(not z & A))
    else:
        assert lost <= 3*errors+14*len(dates)
    return errors


def check_single(E, ages):
    a, b, d = ages
    count = 0
    for order in ORDERS:
        ell = length(ages, order)
        assert ell >= F(11, 32)*max(b, ages[order.index(A)])
        for z in MASKS:
            trace(E, ages, order, (), (z,))
        total = 0
        for s, z, m in product(range(1-d, E), MASKS, MASKS):
            errors = trace(E, ages, order, (s,), (z, m))
            total += errors*W[z]*W[m]
            count += 1
        assert 3*total == 32*E*15*ell
    if a == d:
        assert all(length(ages, order) == 3*d for order in ORDERS)
    return count


def check_double(E, ages):
    count = 0
    for order in ORDERS:
        for dates in combinations(range(1-ages[2], E), 2):
            for values in product(MASKS, repeat=3):
                trace(E, ages, order, dates, values)
                count += 1
    return count


def main():
    examples = ((5, (1, 2, 3)), (3, (1, 1, 17)), (4, (2, 9, 13)),
                (3, (19, 19, 19)), (8, (2, 5, 5)))
    result = {
        "orders": len(ORDERS),
        "information_tests": check_information(),
        "arbitrary_command_replays": check_storage(4),
        "single_flag_replays": sum(check_single(E, ages) for E, ages in examples),
        "double_flag_replays": check_double(5, (1, 2, 3)),
        "length_for_ages_2_9_13_by_position_of_A": [
            str(length((2, 9, 13), order)) for order in
            ((1, 2, 4), (2, 1, 4), (2, 4, 1))],
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
