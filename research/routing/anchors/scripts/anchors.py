#!/usr/bin/env python3
"""Five deterministic FIFO traces. Run with Python 3, no dependencies."""

import json
from collections import deque
from fractions import Fraction
from typing import NamedTuple


class Counts(NamedTuple):
    drops: int
    delivered: int
    failed: int
    attempts: int

    @property
    def cost(self):
        return Fraction(self.attempts, self.delivered)


def simulate(capacity: int, up: str, actions: str) -> Counts:
    """Each symbol denotes a slot. '-' means no route up or no attempt."""
    assert capacity >= 1 and len(actions) == len(up) > 0
    assert set(actions + up) <= set("AB-")
    queue = deque()
    drops = delivered = failed = attempts = 0
    for packet, (link, action) in enumerate(zip(up, actions), start=1):
        if len(queue) == capacity:
            drops += 1
        else:
            queue.append(packet)
        if queue and action != "-":
            attempts += 1
            if action == link:
                queue.popleft()
                delivered += 1
            else:
                failed += 1
        assert len(queue) <= capacity
        assert packet == drops + delivered + len(queue)
        assert attempts == delivered + failed
    # The recovered link drains one queued packet per attempt, without arrivals.
    while queue:
        attempts += 1
        queue.popleft()
        delivered += 1
    assert len(up) == delivered + drops and delivered > 0
    assert attempts == delivered + failed
    return Counts(drops, delivered, failed, attempts)


# name, K, up link, fresh actions, expected stale counts, expected fresh counts
# Stale always selects A. The first three traces have a persistent bypass.
CASES = (
    ("advantage", 2, "BBBBB", "ABBBB", (3, 2, 5, 7), (0, 5, 1, 6)),
    ("buffer_boundary", 5, "BBBBB", "ABBBB", (0, 5, 5, 10), (0, 5, 1, 6)),
    ("equal_delay", 2, "BBBBB", "AAAAA", (3, 2, 5, 7), (3, 2, 5, 7)),
    ("no_bypass", 2, "-----", "A----", (3, 2, 5, 7), (3, 2, 1, 3)),
    ("flicker", 2, "BAAAA", "ABBBB", (0, 5, 1, 6), (3, 2, 5, 7)),
)


def main():
    results = {}
    for name, k, up, fresh, stale_ref, fresh_ref in CASES:
        length = len(up)
        stale = "A" * length
        d = len(fresh) - len(fresh.lstrip("A"))
        row = {"K": k, "L": length, "d": d, "up": up}
        for role, actions, expected in (
            ("stale", stale, stale_ref),
            ("fresh", fresh, fresh_ref),
        ):
            counts = simulate(k, up, actions)
            assert counts == expected, (name, role, counts, expected)
            if up == "B" * length:
                # The first successful slot still faces an arrival before service.
                delay = length if role == "stale" else d
                assert counts.drops == max(0, min(length, delay + 1) - k)
                assert counts.failed == delay
            row[role] = dict(actions=actions, **counts._asdict(),
                             attempts_per_delivery=str(counts.cost))
        results[name] = row
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
