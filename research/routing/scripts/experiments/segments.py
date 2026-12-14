"""Exact one-epoch checks for the refresh proof in ../../nodes/proofs/segments.md.

Python 3.11+ standard library. No repository imports or generated data.
Bits 0, 1, 2 are A, B, C. A 1 in a mask denotes a working exit.
"""
import json
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import permutations, product

ROUTES = range(3)
MASKS = range(8)
WEIGHT = (1, 5, 5, 5, 5, 5, 5, 1)
assert sum(WEIGHT) == 32


DETAILS = []


def record(*fields):
    DETAILS.append(fields)


def bit(x, i):
    return (x >> i) & 1


@dataclass(frozen=True, order=True)
class State:
    queue: int
    route: int


STATES = tuple(State(q, i) for q, i in product(MASKS, ROUTES))
START = State(0, 0)


def greedy(state):
    if not bit(state.queue, state.route) or state.queue == 7:
        return state.route
    return next(i for i in ROUTES if not bit(state.queue, i))


def step(state, z, action):
    """Slot transition, with rejection checked before all exit services."""
    change = int(state.route != action)
    rejected = (1 - change) * bit(state.queue, action)
    q = state.queue if change else state.queue | (1 << action)
    return State(q & ~z, action), change + rejected


def packet_replay(state, z, held):
    """Independent packet IDs and drop categories for three fixed-mask slots."""
    initial = {-(i + 1) for i in ROUTES if bit(state.queue, i)}
    relay = [-(i + 1) if bit(state.queue, i) else None for i in ROUTES]
    route = state.route
    delivered, setup, rejected = set(), set(), set()
    for packet in range(3):
        if held is None:
            empty = [i for i, p in enumerate(relay) if p is None]
            action = route if not empty or route in empty else empty[0]
        else:
            action = held
        if action != route:
            setup.add(packet)
            route = action
        elif relay[route] is not None:
            rejected.add(packet)
        else:
            relay[route] = packet
        for i in ROUTES:
            if relay[i] is not None and bit(z, i):
                delivered.add(relay[i])
                relay[i] = None
    residents = {p for p in relay if p is not None}
    groups = (delivered, setup, rejected, residents)
    assert set.union(*groups) == initial | set(range(3))
    assert sum(map(len, groups)) == len(initial) + 3
    assert len(setup) <= (1 if held is not None else 3)
    q = sum(1 << i for i, p in enumerate(relay) if p is not None)
    return State(q, route), len(setup) + len(rejected)


@cache
def epoch(state, z, held=None):
    original = state
    drops = 0
    for _ in range(3):
        action = greedy(state) if held is None else held
        state, d = step(state, z, action)
        drops += d
    assert (state, drops) == packet_replay(original, z, held)
    assert state.queue & z == 0
    if z == 0:
        assert drops == 3 + original.queue.bit_count() - state.queue.bit_count()
    return state, drops


def W(state, z):
    return 1 - bit(z, state.route)


def h(state, z, lam=0):
    return state.queue.bit_count() - 3 if z == 0 else lam * W(state, z)


def check_greedy():
    fresh, transient, post = {}, set(), set()
    for incoming in STATES:
        score = 0
        for z in MASKS:
            state, d = epoch(incoming, z)
            score += WEIGHT[z] * (d + W(state, z))
            post.add((z, state))
            current = state
            # The first copy leaves the state fixed on every subsequent copy.
            for _ in range(2):
                after, cost = epoch(current, z)
                assert cost + W(after, z) - W(current, z) <= 3 * (z == 0)
                if z:
                    assert cost == W(current, z)
                    assert not W(after, z)
                    if cost:
                        transient.add((z, current.route, current.queue))
                else:
                    assert after.queue == 7
                fixed, fixed_cost = epoch(after, z)
                assert fixed == after and fixed_cost == 3 * (z == 0)
                current = after
        fresh[incoming] = score
        assert score <= 22 + 32 * bit(incoming.queue, incoming.route)
    for z, state in post:
        assert fresh[state] - 32 * W(state, z) <= 22
    assert fresh[START] == 22
    assert transient == {(4, 1, 3), (4, 0, 3), (2, 0, 5), (4, 1, 1)}
    state, d = epoch(START, 0)
    assert d == 1 and state.queue.bit_count() == 2 and epoch(state, 0)[1] == 2
    record("g poststates including mask", len(post))
    record("g transient triples (mask, route, queue)", sorted(transient))
    record("g fresh numerator of drops + W, columns q=0..7")
    for i in ROUTES:
        record("ABC"[i], [fresh[State(q, i)] for q in MASKS])
    return fresh


def promote(order, tested):
    """Stable partition, tested lanes first."""
    return tuple(sorted(order, key=lambda i: -bit(tested, i)))


@cache
def recency_epoch(state, order, z):
    """Use only pre-service occupancy for promotion, including setup slots.

    A second slot-by-slot packet ledger computes service, admission, choices
    and the ranking independently of the bit masks used in the first.
    """
    relay = [-(i + 1) if bit(state.queue, i) else None for i in ROUTES]
    initial = {p for p in relay if p is not None}
    route, rank = state.route, list(order)
    delivered, lost = set(), set()
    drops = 0
    for packet in range(3):
        a = state.route
        if bit(state.queue, a):
            a = next((j for j in order if not bit(state.queue, j)), a)
        tested = state.queue | ((1 << a) if a == state.route else 0)
        order = promote(order, tested)
        state, d = step(state, z, a)
        drops += d

        free = [j for j in rank if relay[j] is None]
        if relay[route] is not None:
            lost.add(packet)
            if free:
                route = free[0]
        else:
            relay[route] = packet
        rank = [j for j in rank if relay[j] is not None] + [
            j for j in rank if relay[j] is None]
        for j in ROUTES:
            if relay[j] is not None and bit(z, j):
                delivered.add(relay[j])
                relay[j] = None
        q = sum(1 << j for j, p in enumerate(relay) if p is not None)
        assert state == State(q, route) and tuple(rank) == order
        assert len(lost) == drops
    residents = {p for p in relay if p is not None}
    assert delivered | lost | residents == initial | set(range(3))
    assert len(delivered) + len(lost) + len(residents) == len(initial) + 3
    return state, order, drops


def check_recency():
    table = {(0, 0): 22, (1, 0): 17, (1, 1): 49,
             (2, 0): 18, (2, 1): 49, (3, 1): 50}
    post, unstable = set(), set()
    for incoming, rank in product(STATES, permutations(ROUTES)):
        score = 0
        for z in MASKS:
            s, order, cost = recency_epoch(incoming, rank, z)
            post.add((s, order, z))
            assert not s.queue & z
            score += WEIGHT[z] * (cost + W(s, z))
            if z and W(s, z):
                assert incoming.queue == 0
                assert s.queue.bit_count() == 2 and bit(s.queue, s.route)
                assert z == (7 ^ s.queue)
                unstable.add((z, s.route, s.queue))
        key = incoming.queue.bit_count(), bit(incoming.queue, incoming.route)
        assert score == table[key] <= 22 + 32 * key[1]
    for s, order, z in post:
        n, new_order, cost = recency_epoch(s, order, z)
        assert cost + W(n, z) - W(s, z) <= 3 * (z == 0)
        if z:
            assert cost == W(s, z) and not W(n, z)
        else:
            assert n.queue == 7
        f, later_order, later_cost = recency_epoch(n, new_order, z)
        assert (n, new_order, 3 * (z == 0)) == (f, later_order, later_cost)
    s, order, d = recency_epoch(START, tuple(ROUTES), 0)
    assert d == 1 and s.queue.bit_count() == 2
    assert recency_epoch(s, order, 0)[2] == 2
    assert len(unstable) == 6
    record("recency poststates incl. order and mask", len(post))
    record("recency fresh numerators by full count, installed full", sorted(table.items()))


def check_held():
    post, redraw = set(), {}
    for incoming, action in product(STATES, ROUTES):
        scores = [0, 0]
        nond = 0
        for z in MASKS:
            after, drops = epoch(incoming, z, action)
            post.add((z, after))
            assert bit(after.queue, action) == W(after, z)
            if z:
                assert drops <= 1 + 2 * W(after, z)
                nond += WEIGHT[z] * drops
            for lam in (0, 1):
                scores[lam] += WEIGHT[z] * (drops + h(after, z, lam))
        assert nond <= 61
        if incoming == START:
            assert nond <= 46
        for lam in (0, 1):
            assert scores[lam] >= 30 + 15 * lam + 17 * bit(incoming.queue, incoming.route)
        redraw[incoming, action] = scores
    for (z, state), action in product(post, ROUTES):
        out, cost = epoch(state, z, action)
        for lam in (0, 1):
            adjusted = cost + h(out, z, lam)
            if z:
                assert adjusted >= W(state, z)
            else:
                assert adjusted == 3 + h(state, z)
    for lam in (0, 1):
        oracle = sum(WEIGHT[z] * min(epoch(START, z, i)[1] +
                                      h(epoch(START, z, i)[0], z, lam)
                                      for i in ROUTES) for z in MASKS)
        assert oracle == 15
    record("held poststates including mask", len(post))
    record("held fresh minima for installed empty/full and lambda=0,1")
    for b in (0, 1):
        record(b, [min(v[lam] for (s, _), v in redraw.items() if bit(s.queue, s.route) == b)
                  for lam in (0, 1)])


@cache
def frozen_queue_prefix(state, masks, slots):
    """Unnormalized minimum on nonempty *fixed* masks with queue feedback.

    Giving the controller the fact that the mask is nonempty and fixed can
    only improve its result. Earlier actions affect future groupings.
    """
    if slots == 0:
        return 0
    candidates = []
    for i in ROUTES:
        cost = 0
        groups = {}
        for z in masks:
            post, d = step(state, z, i)
            cost += WEIGHT[z] * d
            groups.setdefault(post, []).append(z)
        candidates.append(cost + sum(frozen_queue_prefix(s, tuple(group), slots - 1)
                                     for s, group in groups.items()))
    return min(candidates)


def old_policy(reported, t):
    if reported == 0:
        return t % 3
    return next(i for i in ROUTES if bit(reported, i))


def check_frozen():
    assert frozen_queue_prefix(START, tuple(range(1, 8)), 4) == 20
    losses = Counter()
    for z in MASKS:
        r_state = g_state = c_state = START
        order = tuple(ROUTES)
        for t in range(4):
            r_state, dr = epoch(r_state, z, old_policy(z, t))
            g_state, dg = epoch(g_state, z)
            c_state, order, dc = recency_epoch(c_state, order, z)
            assert dg == dc
            losses["r", t] += WEIGHT[z] * dr
            losses["g", t] += WEIGHT[z] * dg
    assert [losses["r", t] for t in range(4)] == [17, 2, 2, 3]
    assert [losses["g", t] for t in range(4)] == [16, 7, 3, 3]
    record("frozen losses over 32 per epoch, R and g",
          [[losses[row, t] for t in range(4)] for row in ("r", "g")])


def check_arithmetic():
    # Sanity checks for the displayed affine/quadratic expressions, not a
    # substitute for the all-horizon derivation in the proof note.
    for E in range(2, 20):
        m = min(E, 3)
        assert -(2 + m) + Fraction(8 * E + 6, 5) > 0
        for k in range(1, E + 1):
            assert -5 + Fraction((8 * E + 6) * k, E) > 0
        assert -5 + Fraction(1, 5) * (14 + (8 + Fraction(255, 32)) * (E - 1)) > 0
        for j in range(65):
            r = Fraction(j, 64)
            p = 1 - r
            lam = p + 17 * r / 32
            lower = -(m + 2) + r * (14 + (8 + 15 * lam) * (E - 1))
            uncollected = (15 * p + (30 + 15 * lam) * r - 22 +
                           r * (8 * (E - 1) + 15 * lam * (E - 2)) + p + 4 - m)
            assert lower == uncollected
            for delay in (1, 2, 3, 12):
                n = E + delay - 1
                r_upper = (15 * p**delay + (46 + 61 * (E - 1)) * (1 - p**delay)
                           + 31 * (E - 1) * r * p**delay - m * p**n)
                q_lower = 17 - 20 * (1 - p**(E - 1)) - 3 * r * (E - 1)
                upper = r_upper - q_lower
                coefficient = delay * (61 * E - 30) + 54 * (E - 1) + m * n
                assert lower <= upper <= -(m + 2) + coefficient * r
                if E >= 3:
                    assert coefficient == delay * (61 * E - 27) + 57 * (E - 1)
                if delay == 3:
                    assert coefficient == (240 * E - 138 if E >= 3 else 338)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O, assertions are the checks.")
    check_greedy()
    check_recency()
    check_held()
    check_frozen()
    check_arithmetic()
    record("Verified all 768 one-epoch packet replays and copy invariants.")
    record("Verified 1152 recency packet replays for all six priority orders.")
    print(json.dumps(dict(status="pass", details=DETAILS), indent=2))
