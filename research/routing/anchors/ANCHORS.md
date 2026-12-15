---
id: "anchor-five"
title: "Five paired traces"
state: "S0"
track: "anchor"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-16"
depends_on: []
enables: ["oracle-recovery", "sea-capacity", "proof-one-queue", "sea-relays", "anchor-tree"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "anchors/scripts/anchors.py", "command": "python anchors/scripts/anchors.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Five paired traces

Each slot offers one packet **before** service. The buffer starts empty. Full buffers
reject the incoming packet. After five slots all residents drain on a reliable link,
without new traffic. Count every data attempt, including failures and drain.
Each entry below gives **drops, deliveries, attempts** in that order.

| Case | Capacity | Working link by slot | Alternative actions | Always A | Alternative |
|---|---:|---|---|---|---|
| Persistent bypass | 2 | BBBBB | ABBBB | 3, 2, 7 | 0, 5, 6 |
| Buffer fits the burst | 5 | BBBBB | ABBBB | 0, 5, 10 | 0, 5, 6 |
| Same response delay | 2 | BBBBB | AAAAA | 3, 2, 7 | 3, 2, 7 |
| No bypass | 2 | — — — — — | A then wait | 3, 2, 7 | 3, 2, 3 |
| Recovery just after the switch | 2 | BAAAA | ABBBB | 0, 5, 6 | 3, 2, 7 |

The alternative in the last row commits to B for four slots. It tests a
specific reaction policy. It does not represent continuous re-estimation.
The [independent packet queue](scripts/anchors.py) verifies each count and
prints the exact attempt ratios. The terminal drain is part of the model.

## Further cases

See the [graph examples](graphs.md) and [five mixed-age examples](controller.md) for the later extensions.

For longer horizons, see the [three-epoch checks and frozen limits](epochs.md).

For the rare-redraw scaling, use [five exact controls](rare.md).
For delivery floors, see [the four rate checks](rate.md).

[One spare relay, competing sources and selective waiting](spare.md)

## Connected nodes

- Enables [Independent recovery of all five anchors](../nodes/oracles/recovery.md)
- Enables [How a missed slot becomes a loss](../nodes/sea/capacity.md)
- Enables [Waiting alone cannot lower losses in a single queue](../nodes/proofs/one-queue.md)
- Enables [What can a sender know about the next relay?](../nodes/sea/relays.md)
- Enables [Five checks on a collection tree](tree.md)
- [Research index](../INDEX.md)
