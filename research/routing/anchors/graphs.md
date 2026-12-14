---
id: "anchor-graphs"
title: "Five finite queue graphs"
state: "S0"
track: "anchor"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-storage", "hybrid-recovery"]
enables: ["oracle-graphs", "sea-pressure", "proof-graph-cases"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "anchors/scripts/graph_anchors.py", "command": "python anchors/scripts/graph_anchors.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Five finite queue graphs

Vertex 0 receives unit offers from empty. Between offers, take legal moves one at a time until none remains. A transfer from u to v needs a free slot at v and q[u] > q[v] + h. Stop when the source is full and the graph is stable. Call this state E. Enable exits, stop offering units, and relax to R. An exit at u removes a unit when q[u] exceeds its exit gap.

| Case | Capacity | E | Admitted | R | Released | Fill orders | Recovery orders |
|---|---|---|---:|---|---:|---:|---:|
| Tandem | (11,11) | (11,9) | 20 | (4,2) | 14 | 1 | 2,042 |
| Diamond | (4,3,3,3) | (4,3,3,2) | 12 | (3,2,2,1) | 4 | 32 | 16 |
| Cycle | (6,6,5) | (6,5,4) | 15 | (2,1,3) | 9 | 1 | 44 |
| Neck 3 | (9,3,6) | (9,3,2) | 14 | (9,3,2) | 0 | 1 | 1 |
| Neck 4 | (9,4,6) | (9,4,3) | 16 | (4,3,2) | 7 | 1 | 32 |

- The tandem uses 0 → 1 with transfer and exit gaps of 2. Timing matters. Offering 12 units before any moves fills vertex 0, refuses the twelfth unit, then settles at (6,5).
- The diamond uses 0 → 1 → 3 and 0 → 2 → 3 with all gaps 1, including the exit at 3. The second offer can settle at (1,1,0,0) or (1,0,1,0). Agreement at saturation leaves room for different earlier states.
- The cycle uses 0 → 1 → 2 → 0 with all gaps 1 and an exit at 1. Recovery requires the return edge 2 → 0 because vertex 2 loses a unit.
- Both necks use 0 → 1 → 2 with transfer gaps 1 and exit gap 2 at vertex 2. At (9,3,2) the full middle queue prevents a move from 0 despite the gap of 6. Ignoring capacity during backward relaxation would incorrectly predict (4,3,2). One extra middle slot enables two more admissions and seven departures.

The [exhaustive enumerator](scripts/graph_anchors.py) checks extremality
against every capacity-valid state and counts every legal order. The empty
order counts once. Recovery begins only after saturation. These graph
examples retain the gates and enable exits, so their delivery counts use a
different endpoint from the earlier reliable flush.

## Connected nodes

- Uses [How much storage can backpressure actually use?](../nodes/proofs/storage.md)
- Uses [What wakes a held queue after interference clears?](../nodes/hybrid/recovery.md)
- Enables [Independent enumeration of directed graphs and outage sets](../nodes/oracles/graph-checks.md)
- Enables [Legal transfers and equilibrium bounds](../nodes/sea/pressure.md)
- Enables [Five explicit graph instances verified in Lean](../nodes/proofs/graph-cases.md)
- [Research index](../INDEX.md)
