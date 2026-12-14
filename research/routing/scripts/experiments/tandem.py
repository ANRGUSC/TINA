#!/usr/bin/env python3
"""Packet replay for a source, one relay, and a blocked sink.

Run with Python 3. Capacities S and K include any packet in service. A first
hop always counts even if the relay discards the packet. The final drain
releases the pressure gate and forwards each remaining packet reliably.
"""

import json
from fractions import Fraction
from itertools import product
from typing import NamedTuple


class Outcome(NamedTuple):
    source: int
    relay: int
    source_drops: int
    relay_drops: int
    first_hops: int
    failed: int
    delivered: int
    attempts: int

    @property
    def lost(self):
        return self.source_drops + self.relay_drops

    @property
    def cost(self):
        return Fraction(self.attempts, self.delivered)


def run(s, k, h, retries, pressure):
    """The retry bit is consulted only by pressure, only on a nonempty relay."""
    source, relay = [], []
    source_drops, relay_drops, delivered = [], [], []
    first = failed = 0
    for packet, retry in enumerate(retries):
        if len(source) < s:
            source.append(packet)
        else:
            source_drops.append(packet)
        if source and (not pressure or len(source) > len(relay) + h):
            first += 1
            moving = source.pop(0)
            if len(relay) < k:
                relay.append(moving)
            else:
                relay_drops.append(moving)
        if relay and (not pressure or retry):
            failed += 1
        assert len(source) <= s and len(relay) <= k
        assert packet + 1 == len(source) + len(relay) + len(source_drops) + len(relay_drops)

    # Keep pre-drain state for comparison with the predicted queues.
    resident = len(source), len(relay)
    attempts = first + failed
    while relay:
        attempts += 1
        delivered.append(relay.pop(0))
    while source:
        attempts += 1
        relay.append(source.pop(0))
        attempts += 1
        delivered.append(relay.pop(0))
    assert delivered == sorted(delivered)
    assert sorted(delivered + source_drops + relay_drops) == list(range(len(retries)))
    return Outcome(*resident, len(source_drops), len(relay_drops), first, failed,
                   len(delivered), attempts)


def check(s, k, h, retries, tree):
    n = len(retries)
    p = run(s, k, h, retries, True)
    reachable = min(k, max(0, s - h))
    limit = min(s, k + h) + reachable
    q = min(reachable, (max(0, n - h) + 1) // 2)
    overflow = max(0, n - limit)
    assert p.relay == q and p.source == min(n, limit) - q, (s, k, h, n, p)
    assert p.source_drops == (overflow if s <= k + h else 0)
    assert p.relay_drops == (overflow if s > k + h else 0)
    assert p.first_hops == p.relay + p.relay_drops
    assert p.failed == (sum(retries[h:]) if s > h else 0)
    assert p.attempts == 2 * p.delivered + p.failed + p.relay_drops
    assert tree == Outcome(0, min(n, k), 0, max(0, n - k), n, n, min(n, k),
                           2 * n + min(n, k))
    cheaper = p.attempts * tree.delivered < tree.attempts * p.delivered
    assert (p.lost < tree.lost) == (limit > k and n > k)
    assert (p.lost > tree.lost) == (limit < k and n > limit)
    if limit >= k:
        assert cheaper == (n > k or p.failed < n), (s, k, h, n, p)
    assert (cheaper and p.lost < tree.lost) == (limit > k and n > k)
    if s == k + h:
        assert p.lost == max(0, n - (2 * k + h))
    return p


def compare(s, k, h, n):
    retries = (True,) * n
    tree = run(s, k, h, retries, False)
    pressure = check(s, k, h, retries, tree)
    return {
        name: dict(outcome._asdict(), cost=str(outcome.cost))
        for name, outcome in (("tree", tree), ("pressure", pressure))
    }


def main():
    schedule_cases = balanced_cases = general_cases = 0
    for k in range(1, 6):
        for h in range(5):
            for s in range(1, 10):
                for n in range(1, 9):
                    tree = run(s, k, h, (True,) * n, False)
                    for retries in product((False, True), repeat=n):
                        check(s, k, h, retries, tree)
                        schedule_cases += 1
                        balanced_cases += int(s == k + h)
    for k in range(1, 13):
        for h in range(6):
            for s in range(1, k + h + 3):
                for n in range(1, 33):
                    retries = (True,) * n
                    check(s, k, h, retries, run(s, k, h, retries, False))
                    general_cases += 1

    equal = compare(11, 11, 2, 21)
    balanced = compare(13, 11, 2, 21)
    small = compare(1, 3, 0, 4)
    assert equal["pressure"]["source_drops"] == 1
    assert balanced["pressure"]["source_drops"] == 0
    assert small["pressure"]["cost"] == "4" and small["tree"]["cost"] == "11/3"
    print(json.dumps({
        "all_retry_patterns": schedule_cases,
        "balanced_subset": balanced_cases,
        "larger_grid_with_every_retry": general_cases,
        "S11_K11_H2_n21": equal,
        "S13_K11_H2_n21": balanced,
        "S1_K3_H0_n4": small,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    main()
