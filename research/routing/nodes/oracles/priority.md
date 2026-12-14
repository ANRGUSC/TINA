---
id: "oracle-priority"
title: "Direct checks of priorities and the retry correction"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-priority", "proof-residual"]
enables: ["oracle-graph-review"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/valuecheck.py", "command": "python scripts/experiments/valuecheck.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Direct checks of priorities and the retry correction

Run [valuecheck.py](../../scripts/experiments/valuecheck.py) with Python 3.9 or newer. The grid uses sorted capacities 0–4 on two vertices and 0–2 on three, plus the chain below. For each ordered pair of distinct vertices in the grid, the arc is absent or has any effective positive integer gap. All exits stay closed.

For every stable start and multiset of up to four requests, the search interleaves unit admissions with legal transfers in any order. It records every settled endpoint of each accepted submultiset. Any prefix can finish settling because each transfer strictly decreases the sum of squared occupancies. A separate search chooses one source at a time and requires success after **every** relaxation. The two searches agree on which multisets are feasible.

For each assignment of source values in {0, 1, 2, 3}, select requests by descending value, keeping each when the enlarged selection is feasible. Compare this selection with independent maxima over all feasible submultisets for total value, total count and each count above a threshold. Thresholds at least 3 give zero. Identical feasible families reuse the same comparison.

Across **166 graphs**, **2,494 stable starts** and **69,090 demand instances**, all **3,766,560 priority instances** passed. For each accepted multiset and settled endpoint, let A count admissions and r be the largest number of skipped units that can be admitted from there, using each skipped unit at most once. All **237,400** cases satisfied OPT ≤ 2A + r, where OPT is the best original count. These cases allow arbitrary skips. Separately, offering the whole batch before any transfer and refusing only at full queues gave **7,049** outcomes with a refusal while a move was available. In **230** of these, OPT exceeded 2A.

## A sharp three-queue case

Take the unit-gap chain 0 → 1 → 2 with capacities (3,2,1), starting at (2,1,0). Admit at 0 and transfer to 1. Refuse both requests at 1 while the state is (2,2,0), then transfer to 2. The settled state (2,1,1) admits just one retry. In order 1,1,0 with full relaxation, all three fit and the chain ends at (3,2,1). Thus OPT = 3 = 2 × 1 + 1.

## Connected nodes

- Uses [One finite batch is optimal at every priority threshold](../proofs/priority.md)
- Uses [Measure the cost of refusing before queues settle](../proofs/residual.md)
- Enables [Independent build and reading of the graph results](graph-audit.md)
- [Research index](../../INDEX.md)
