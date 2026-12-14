#!/usr/bin/env python3
"""Independent finite searches for counterexamples. Run with plain Python 3.

Every capacity here is physical. Counts include the reliable final drain.
Integer weights represent exact probabilities. The searches take ratios only
after summing weighted counts, except for one deliberate comparison of metrics.
"""

import json
from fractions import Fraction
from itertools import product
from typing import NamedTuple


class Counts(NamedTuple):
    lost: int
    delivered: int
    failed: int
    attempts: int

    @property
    def cost(self):
        return Fraction(self.attempts, self.delivered)


def pool(weighted):
    lost = delivered = failed = attempts = 0
    for w, c in weighted:
        lost += w * c.lost
        delivered += w * c.delivered
        failed += w * c.failed
        attempts += w * c.attempts
    return Counts(lost, delivered, failed, attempts)


def fifo(k, slots):
    """Replay hit, failure and idle slots on actual packet numbers."""
    waiting, lost, received = [], [], []
    attempts = failed = 0
    for packet, slot in enumerate(slots):
        (lost if len(waiting) == k else waiting).append(packet)
        if slot != "I":
            attempts += 1
            if slot == "H":
                received.append(waiting.pop(0))
            else:
                assert slot == "F"
                failed += 1
        assert len(waiting) <= k
    while waiting:
        attempts += 1
        received.append(waiting.pop(0))
    assert received == sorted(received)
    assert sorted(lost + received) == list(range(len(slots)))
    return Counts(len(lost), len(received), failed, attempts)


def check_fifo():
    schedules = prefixes = 0
    for n in range(9):
        for slots in product("HFI", repeat=n):
            misses = sum(slot != "H" for slot in slots[:-1])
            for k in range(1, n + 2):
                got = fifo(k, slots)
                assert got.lost == max(0, misses - (k - 1)), (k, slots, got)
                assert got.failed == slots.count("F")
                assert got.attempts == got.delivered + got.failed
                assert got.delivered >= min(k, n)
                schedules += 1
    for n in range(1, 25):
        for k in range(1, n + 3):
            stale = fifo(k, "F" * n)
            for d in range(n + 2):
                fresh = fifo(k, ("F" * d + "H" * n)[:n])
                assert fresh.lost == max(0, min(n, d + 1) - k)
                assert (fresh.cost < stale.cost) == (d < n)
                assert (fresh.lost < stale.lost) == (k < n and d + 1 < n)
                prefixes += 1
    return {"schedules_and_capacities": schedules, "persistent_cases": prefixes}


def ack_slots(links):
    """Start A. Flip after each failed attempt using its ACK status only."""
    route = 0
    for up in links:
        if route == up:
            yield "H"
        else:
            yield "F"
            route = 1 - route


def sign(x):
    return (x > 0) - (x < 0)


def check_switching():
    # First working link is uniform. Each subsequent link flips with
    # probability r/8, independently of previous flips and of the controller.
    cells = 0
    example = {}
    for n in range(1, 10):
        total = 2 * 8 ** (n - 1)
        for k in range(1, n + 2):
            paths = []
            for links in product((0, 1), repeat=n):
                flips = sum(a != b for a, b in zip(links, links[1:]))
                static = fifo(k, tuple("HF"[up] for up in links))
                ack = fifo(k, tuple(ack_slots(links)))
                assert ack.failed == links[0] + flips
                if n == 6 and k == 2 and flips == n - 1:
                    assert ack.lost > static.lost and ack.cost > static.cost
                paths.append((flips, static, ack))
            for r in range(9):
                weights = [r ** j * (8 - r) ** (n - 1 - j) for j in range(n)]
                static = pool((weights[j], s) for j, s, _ in paths)
                ack = pool((weights[j], a) for j, _, a in paths)
                assert static.delivered + static.lost == total * n
                assert ack.delivered + ack.lost == total * n
                assert 2 * static.failed == total * n
                assert 8 * ack.failed == total * (4 + (n - 1) * r)
                assert sign(ack.cost - static.cost) == (sign(r - 4) if n > 1 else 0)
                loss_sign = sign(r - 4) if n >= 3 and k < n else 0
                assert sign(ack.lost - static.lost) == loss_sign, (n, k, r)
                if k == 2 and n >= 2:
                    assert 8 * (ack.lost - static.lost) == total * (n - 2) * (r - 4)
                if n == 6 and k == 2 and r in (0, 4, 8):
                    example[str(Fraction(r, 8))] = {
                        name: [str(Fraction(c.lost, total)), str(c.cost)]
                        for name, c in (("static", static), ("ack", ack))
                    }
                cells += 1
    return {"length_capacity_probability_cases": cells,
            "L6_K2_by_flip_probability__expected_losses_and_cost": example}


def relays(n, k, blocked, word=None, discard_failed=False):
    """One first hop, then one attempt per nonempty relay, then next slot.

    A word is a fixed route list. Without a word, choose by queue lengths
    before the current first hop. The blocked relay is hidden from selection.
    """
    queues = [[], []]
    lost, received = [], []
    attempts = failed = 0
    for packet in range(n):
        route = word[packet] if word is not None else int(len(queues[1]) < len(queues[0]))
        attempts += 1
        selected = queues[route]
        (lost if len(selected) == k else selected).append(packet)
        for relay, q in enumerate(queues):
            if q:
                attempts += 1
                if relay == blocked:
                    failed += 1
                    if discard_failed:
                        lost.append(q.pop(0))
                else:
                    received.append(q.pop(0))
        assert all(len(q) <= k for q in queues)
    for q in queues:
        while q:
            attempts += 1
            received.append(q.pop(0))
    assert sorted(lost + received) == list(range(n))
    assert attempts == n + len(received) + failed
    return Counts(len(lost), len(received), failed, attempts)


def both_states(n, k, word=None):
    outcomes = tuple(relays(n, k, bad, word) for bad in (0, 1))
    if word is not None:
        for bad, c in enumerate(outcomes):
            assert c.lost == max(0, word.count(bad) - k)
            assert c.failed == (n - word.index(bad) if bad in word else 0)
    return outcomes


def posterior(pair, r):
    # A is blocked with probability r/8. B is blocked otherwise.
    return pool(((r, pair[0]), (8 - r, pair[1])))


def check_relays():
    words = cases = 0
    for n in range(1, 11):
        for k in range(1, n + 2):
            fresh = both_states(n, k)
            stale = {w: both_states(n, k, w) for w in product((0, 1), repeat=n)}
            words += len(stale)
            a = max(0, n - k)
            h = min(k, a)
            for r in range(5):
                f = posterior(fresh, r)
                assert f.lost == 0 and f.failed == n * r
                assert f.cost == 2 + Fraction(r, 8)
                static = posterior(stale[(0,) * n], r)
                assert f.attempts - static.attempts == r * a
                assert (f.cost < static.cost) == (r > 0 and n > k)
                losses, costs = [], []
                for w, pair in stale.items():
                    s = posterior(pair, r)
                    y = min(h, w.count(1 - w[0]))
                    assert s.lost >= r * (a - y), (n, k, r, w, s)
                    assert s.failed >= n * r + (8 - r) * y, (n, k, r, w, s)
                    losses.append(s.lost)
                    costs.append(s.cost)
                    cases += 1
                assert min(losses) == r * max(0, n - 2 * k)
                assert (min(losses) > f.lost) == (r > 0 and n > 2 * k)
                assert (min(costs) > f.cost) == (r > 0 and n > k)
                endpoints = []
                for y in range(h + 1):
                    w = (0,) * (n - y) + (1,) * y
                    s = posterior(stale[w], r)
                    assert s.lost == r * (a - y)
                    assert s.failed == n * r + (8 - r) * y
                    if y in (0, h):
                        endpoints.append(s.cost)
                assert min(costs) == min(endpoints), (n, k, r)
    return {"stale_words_and_capacities": words, "word_capacity_probability_cases": cases}


def check_prefix_feedback():
    """Search pairs of words agreeing through slot m. After that their
    continuations can depend arbitrarily on which relay is blocked.
    """
    candidates = settings = 0
    for n in range(1, 8):
        for k in range(1, n + 2):
            cache = {w: both_states(n, k, w) for w in product((0, 1), repeat=n)}
            for m in range(n + 1):
                a = max(0, m - k)
                h = min(k, a)
                suffixes = list(product((0, 1), repeat=n - m))
                min_loss = [8 * n] * 5
                min_cost = [None] * 5
                for prefix in product((0, 1), repeat=m):
                    for u, v in product(suffixes, repeat=2):
                        outcomes = (cache[prefix + u][0], cache[prefix + v][1])
                        candidates += 1
                        for r in range(5):
                            c = posterior(outcomes, r)
                            min_loss[r] = min(min_loss[r], c.lost)
                            best = min_cost[r]
                            if (best is None or
                                    c.attempts * best.delivered < best.attempts * c.delivered):
                                min_cost[r] = c
                for r in range(5):
                    settings += 1
                    assert min_loss[r] == r * max(0, m - 2 * k)
                    assert (min_cost[r].cost > 2 + Fraction(r, 8)) == (r > 0 and m > k)
                    endpoints = []
                    for y in range(h + 1):
                        w = (0,) * (m - y) + (1,) * y
                        # Once the state is known, send only to the good relay.
                        pair = (cache[w + (1,) * (n - m)][0], cache[w + (0,) * (n - m)][1])
                        c = posterior(pair, r)
                        assert c.lost == r * (a - y)
                        assert c.failed == (n * r if m else 0) + ((8 - r) * (n - m + y) if y else 0)
                        if y == h:
                            assert c.lost == min_loss[r]
                        if y in (0, h):
                            endpoints.append(c.cost)
                    assert min_cost[r].cost == min(endpoints), (n, k, m, r)
    return {"contingent_pairs_and_capacities": candidates,
            "length_capacity_feedback_probability_cases": settings}


def check_assumptions():
    # n=3, K=1, p=1/8. Two aggregation rules rank the same policies differently.
    ranking = {}
    for w in ("AAA", "AAB"):
        pair = both_states(3, 1, tuple("AB".index(link) for link in w))
        pooled = posterior(pair, 1).cost
        mean = (pair[0].cost + 7 * pair[1].cost) / 8
        ranking[w] = (pooled, mean)
    assert ranking["AAA"][0] < ranking["AAB"][0]
    assert ranking["AAA"][1] > ranking["AAB"][1]

    # Dropping at the first failure destroys the queue signal.
    for bad in (0, 1):
        fresh = relays(3, 1, bad, discard_failed=True)
        static = relays(3, 1, bad, (0, 0, 0), discard_failed=True)
        assert fresh == static
    return {"n3_K1_p1over8__pooled_and_mean_cost": {
        w: [str(value) for value in pair] for w, pair in ranking.items()
    }, "discard_after_one_failure_matches_static": True}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    print(json.dumps({"fifo": check_fifo(), "switching": check_switching(),
                      "relays": check_relays(), "prefix_feedback": check_prefix_feedback(),
                      "assumptions": check_assumptions()},
                     sort_keys=True, indent=2))
