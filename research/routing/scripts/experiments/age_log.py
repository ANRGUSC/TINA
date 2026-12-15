"""Exhaustive one-stretch checks for the resident threshold in age-log.md."""
from itertools import product
import json


def first(bits):
    """A singleton bit, or zero for no label."""
    return bits & -bits


def step(m, k, state, entrances, exits):
    """Use only pre-slot queues, probe pointer and last visible discharge."""
    q, pointer, priority = state
    count = q.bit_count()
    choice = 0
    if count < k:
        choice = (1 << pointer) & ~q
        pointer = (pointer + 1) % m
    elif count == k:
        empty = ((1 << m) - 1) ^ q
        choice = (priority & empty) or first(empty)
    assert not (choice & q)
    admission = choice & entrances
    occupied = q | admission
    assert occupied.bit_count() + bool(choice) <= k + 2
    after = occupied & ~exits
    assert after.bit_count() <= k + 1
    priority = first(q & ~after) or priority
    return (after, pointer, priority), choice, admission


def check(m, k):
    masks = range(1 << m)
    priorities = [0] + [1 << i for i in range(m)]
    cases = rich_cases = discharged = from_cap = 0
    for q, p, h, entrances, exits in product(masks, range(m), priorities, masks, masks):
        if q.bit_count() > k + 1:
            continue
        cases += 1
        rich = (entrances & ~exits).bit_count() >= k
        rich_cases += rich
        opening = q & exits
        state = q, p, h
        for slot in range(m + 1):
            before = state[0]
            new, action, _ = step(m, k, state, entrances, exits)
            # Flipping every live-exit entrance cannot alter observations.
            assert step(m, k, state, entrances ^ exits, exits)[:2] == (new, action)
            state = new
            if slot == 0:
                assert before & ~state[0] == opening
                if before.bit_count() == k + 1:
                    assert action == 0
            else:
                assert not (before & ~state[0])
            if opening:
                assert state[0].bit_count() <= k
                assert state[2] == first(opening)
        if rich:
            assert state[0].bit_count() >= k
            if opening:
                discharged += 1
                from_cap += q.bit_count() == k + 1
                assert state[0].bit_count() == k
                # The next decision is the first one guaranteed to exploit.
                for bits in (entrances & ~exits, entrances | exits):
                    new, action, admission = step(m, k, state, bits, exits)
                    assert new == state and action == first(opening)
                    assert admission == (action & bits)
    assert from_cap > 0
    return cases, rich_cases, discharged, from_cap


if __name__ == "__main__":
    counts = [check(m, k) for m in range(2, 5) for k in range(1, m)]
    names = ["starts", "rich", "rich_with_discharge", "rich_with_discharge_from_cap"]
    print(json.dumps(dict(zip(names, map(sum, zip(*counts)))), indent=2))
