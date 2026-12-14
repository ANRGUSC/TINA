"""Frozen-mask classification of initial observations.

Run with python scripts/experiments/visibility.py from the research directory.
Every expectation printed or compared is multiplied by 32.
No external files or libraries are needed.
"""
import json
from collections import Counter
from functools import cache
from itertools import product

MASKS = range(8)
ROUTES = range(3)
W = (1, 5, 5, 5, 5, 5, 5, 1)
ALL = tuple(MASKS)
SINGLETONS = tuple((z,) for z in MASKS)
LABEL = ("none", "A", "B", "AB", "C", "AC", "BC", "ABC")


DETAILS = []


def record(*fields):
    DETAILS.append(fields)


def live(z, j):
    return bool(z & (1 << j))


def raw(S):
    return tuple(tuple(z for z in MASKS if z & S == bits)
                 for bits in MASKS if bits & ~S == 0)


def partitions(worlds):
    """One copy of every set partition, ordered by first appearance."""
    if not worlds:
        yield ()
        return
    last = worlds[-1]
    for old in partitions(worlds[:-1]):
        yield old + ((last,),)
        for j in range(len(old)):
            yield old[:j] + (old[j] + (last,),) + old[j+1:]


# Only the six proper nonempty masks constrain a message for strict victory.
ALLOWED = (frozenset(ROUTES), {0}, {1}, {0}, {2}, {0}, {1, 2},
           frozenset(ROUTES))


def compatible(group):
    choices = set(ROUTES)
    for z in group:
        choices &= ALLOWED[z]
    return choices


def matching(group):
    """First action working on all live masks and preferring A when required."""
    return min(compatible(group))


def oracle_cost(z, j):
    """Cost on nonempty z if every mask bit is revealed before epoch 1."""
    assert z
    return int(j != 0) if live(z, j) else 3


@cache
def revealed_nonempty(group):
    return min(sum(W[z] * oracle_cost(z, j) for z in group if z)
               for j in ROUTES)


@cache
def affine_options(group):
    """No subsequent report. Lines are slope, intercept, visited bit set."""
    bad = [sum(W[z] for z in group if not live(z, j)) for j in ROUTES]
    total = sum(W[z] for z in group)
    options = []
    for J in range(1, 8):
        visits = [j for j in ROUTES if live(J, j)]
        first = sum(2 * bad[j] + (total - bad[j] if j else 0) for j in visits)
        slope = 3 * min(bad[j] for j in visits)
        options.append((slope, first - slope * len(visits), J))
    return tuple(options)


@cache
def closed(group, E):
    return min(a * E + b for a, b, J in affine_options(group)
               if J.bit_count() <= E)


def best_line_after_three(group):
    lines = affine_options(group)
    _, a, b, J = min((a * 3 + b, a, b, J) for a, b, J in lines)
    assert all(a <= a2 and 3 * a + b <= 3 * a2 + b2 for a2, b2, _ in lines)
    return a, b, J


@cache
def packet_epoch(z, q, i, j):
    """Offer, setup, relay capacity and service in three separate slots."""
    drops = 0
    for _ in range(3):
        if i != j:
            drops += 1
            i = j
        elif q & (1 << i):
            drops += 1
        else:
            q |= 1 << i
        q &= ~z
    return q, drops


@cache
def open_loop(group, remaining, i=0, visited=0):
    """Packet-based Bellman value without any subsequent reports."""
    if remaining == 0:
        return 0
    scores = []
    for j in ROUTES:
        stage = 0
        for z in group:
            q = visited & ~z
            after, cost = packet_epoch(z, q, i, j)
            assert after == (visited | (1 << j)) & ~z
            stage += W[z] * cost
        scores.append(stage + open_loop(group, remaining - 1, j, visited | (1 << j)))
    return min(scores)


@cache
def delayed_full(group, E, reveal, i=0, visited=0):
    """Independent packet Bellman check. 'reveal' epochs until full access."""
    if E == 0:
        return 0
    if reveal == 0:
        return sum(open_loop((z,), E, i, visited) for z in group)
    if reveal >= E:
        return open_loop(group, E, i, visited)
    values = []
    for j in ROUTES:
        stage = sum(W[z] * packet_epoch(z, visited & ~z, i, j)[1] for z in group)
        values.append(stage + delayed_full(group, E-1, reveal-1, j, visited | (1 << j)))
    return min(values)


@cache
def causal(group, future, i=0, visited=0):
    """Bellman minimum with a prescribed sequence of later transcript maps."""
    if not future:
        return open_loop(group, 1, i, visited)
    refined = tuple(tuple(z for z in group if z in cell)
                    for cell in future[0] if any(z in cell for z in group))
    assert sorted(z for g in refined for z in g) == list(group)
    costs = []
    for j in ROUTES:
        cost = sum(W[z] * packet_epoch(z, visited & ~z, i, j)[1] for z in group)
        cost += sum(causal(g, future[1:], j, visited | (1 << j)) for g in refined)
        costs.append(cost)
    return min(costs)


def all_groups():
    for mask in range(1, 256):
        yield tuple(z for z in MASKS if mask & (1 << z))


def check_groups():
    for group in all_groups():
        for E in range(1, 8):
            assert closed(group, E) == open_loop(group, E)
            if E >= 2:
                expected = revealed_nonempty(group) + (0 in group) * (3 * E - min(3, E))
                assert delayed_full(group, E, 1) == expected
        if compatible(group):
            j = matching(group)
            assert all(live(z, j) for z in group if z)
        for z in group:
            if z in (0, 7):
                continue
            for j in ROUTES:
                penalty = W[z] * (oracle_cost(z, j) - int(not live(z, 0)))
                assert (penalty == 0) == (j in ALLOWED[z])
                assert penalty == 0 or penalty >= 5


def check_raw():
    # (nonempty mass cost with disclosure at t=1, no-later slope, intercept)
    expected = ((45, 48, -16), (25, 18, 4), (31, 18, 10), (15, 3, 14),
                (31, 18, 10), (15, 3, 14), (26, 3, 25), (15, 3, 12))
    record("raw labels | full at t=1 minus H-m | no later at E=2 | slope, intercept E>=3")
    for S in range(8):
        partition = raw(S)
        sufficient = bool(S & 1 and S & 6)
        assert sufficient == all(compatible(g) for g in partition)
        immediate = sum(revealed_nonempty(g) for g in partition)
        lines = [best_line_after_three(g) for g in partition]
        a, b = sum(t[0] for t in lines), sum(t[1] for t in lines)
        assert (immediate, a, b) == expected[S]
        at_two = sum(closed(g, 2) for g in partition)
        assert at_two == 2 * a + b + (S == 7)
        for E in range(2, 8):
            v = [sum(delayed_full(g, E, reveal) for g in partition)
                 for reveal in range(1, E + 1)]
            assert v == sorted(v)
            assert v[0] == immediate + 3 * E - min(3, E)
            assert v[-1] == a * E + b + ((S == 7) and E == 2)
            assert all((x < 3 * E + 17) == sufficient and x != 3 * E + 17 for x in v)
        record(LABEL[S], immediate, at_two, (a, b))


def check_all_partitions():
    seen = Counter()
    for partition in partitions(ALL):
        C = sum(revealed_nonempty(g) for g in partition)
        excess = C - 15
        winning = all(compatible(g) for g in partition)
        assert winning == (excess <= 1)
        assert winning or excess >= 5
        assert not winning or len(partition) >= 3
        if winning:
            assert sum(W[z] * int(matching(g) != 0)
                       for g in partition for z in g if z) <= 16
        if excess == 5:
            # Any optimal action on any group must work on every nonempty mask.
            for g in partition:
                for j in ROUTES:
                    if sum(W[z] * oracle_cost(z, j) for z in g if z) == revealed_nonempty(g):
                        assert all(live(z, j) for z in g if z)
        kind = "cross" if winning else ("boundary" if excess == 5 else "strict queue")
        seen[kind, len(partition)] += 1
        for E in (2, 3, 4, 6):
            Q = 3 * E + 17
            lo = sum(delayed_full(g, E, 1) for g in partition)
            hi = sum(open_loop(g, E) for g in partition)
            assert lo == 3 * E - min(E, 3) + C <= hi
            assert (hi < Q) == (lo < Q) == winning
            assert (lo == Q) == (E >= 3 and excess == 5)
            assert (hi == Q) == (E >= 3 and excess == 5 and (0,) in partition)
            if excess == 5:
                for delay in range(1, E + 1):
                    cost = sum(delayed_full(g, E, delay) for g in partition)
                    assert (cost == Q) == (E >= 3 and ((0,) in partition or delay <= E-2))
    assert sum(seen.values()) == 4140
    record("initial transcript partitions by number of messages 1..8")
    for kind in ("cross", "boundary", "strict queue"):
        vals = [seen[kind, i] for i in range(1, 9)]
        record(kind, sum(vals), vals)


def check_boundary_example():
    # A receives preference on mask 3, but report 2/3 compels route B.
    example = ((0, 1), (2, 3), (4,), (5,), (6,), (7,))
    assert sum(revealed_nonempty(g) for g in example) == 20
    for E in (3, 4, 5):
        assert sum(delayed_full(g, E, E-2) for g in example) == 3 * E + 17
        assert sum(delayed_full(g, E, E-1) for g in example) > 3 * E + 17


def check_raw_calendars():
    checked = 0
    for E in range(2, 7):
        values = {}
        # E stands for no report before the end. At full persistence the
        # first receipt time of each exit bit is sufficient for every calendar.
        for dates in product(range(E + 1), repeat=3):
            labels = tuple(sum(1 << j for j in ROUTES if dates[j] == t)
                           for t in range(E))
            sequence = tuple(raw(s) for s in labels)
            result = sum(causal(g, sequence[1:]) for g in sequence[0])
            values[dates] = result
            known = labels[0]
            assert (result < 3 * E + 17) == bool(known & 1 and known & 6)
            assert result != 3 * E + 17
            for j in ROUTES:
                if dates[j]:
                    earlier = dates[:j] + (dates[j] - 1,) + dates[j+1:]
                    assert values[earlier] <= result
            checked += 1
    record("raw first-receipt calendars through E=6", checked)


def check_one_later_bit():
    # At E=3, just one refinement at t=1 can save the two remaining epochs
    # needed for dead-mask storage. Enumerate every binary truth table up
    # to exchanging its symbols, including the constant message.
    borderline = [P for P in partitions(ALL)
                  if sum(revealed_nonempty(g) for g in P) == 20]
    assert len(borderline) == 220
    for code in range(128):
        zero = tuple(z for z in MASKS if not ((code << 1) & (1 << z)))
        one = tuple(z for z in MASKS if z not in zero)
        refinement = (zero, one) if one else (zero,)
        future = (refinement, (ALL,))
        for partition in borderline:
            cost = sum(causal(g, future) for g in partition)
            dead_group = next(g for g in partition if 0 in g)
            assert (cost == 26) == (set(dead_group).intersection(zero) == {0})
            assert cost >= 26
    record("boundary partitions with one extra bit at t=1", 128 * len(borderline))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep the exact assertions.")
    check_groups()
    check_raw()
    check_all_partitions()
    check_boundary_example()
    check_raw_calendars()
    check_one_later_bit()
    record("All checks passed.")
    print(json.dumps(dict(status="pass", details=DETAILS), indent=2))
