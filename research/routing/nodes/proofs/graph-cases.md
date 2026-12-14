---
id: "proof-graph-cases"
title: "Five explicit graph instances verified in Lean"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["anchor-graphs", "proof-walks", "proof-cycles"]
enables: ["causeway-graphs"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/GraphCases.lean", "theorems": ["Pressure.GraphCases.peak_of_check", "Pressure.GraphCases.base_of_check", "Pressure.GraphCases.tandem_counts", "Pressure.GraphCases.diamond_counts", "Pressure.GraphCases.cycle_counts", "Pressure.GraphCases.neck3_counts", "Pressure.GraphCases.neck4_counts"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "anchors/scripts/graph_anchors.py", "command": "python anchors/scripts/graph_anchors.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Five explicit graph instances verified in Lean

[GraphCases.lean](../../lean/Causeway/GraphCases.lean) certifies all five
[finite graphs](../../anchors/graphs.md). For each candidate peak, check
stability, source fullness and a tight incoming edge at every other
positive coordinate. For the base check live stability and a tight
exit or an eligible tight successor at every unsaturated coordinate.
Positive penalties turn these local certificates into terminating walks.

The suffixes `_peak`, `_base`, `_service` and `_counts` verify both
profiles, the release count, and the empty-start and warm executions
for each diagram. Empty-start admissions are 20, 12, 15, 14 and 16.
Warm service limits are 14, 4, 9, 0 and 7. Each returns to the stated
base. The [separate replay](../../anchors/scripts/graph_anchors.py)
enumerates every legal relaxation order for the five cases.

## Connected nodes

- Uses [Five finite queue graphs](../../anchors/graphs.md)
- Uses [Two directed walks certify the storage at a vertex](walks.md)
- Uses [Every warm burst has the same service limit](cycles.md)
- Enables [How much traffic fits during an outage?](../../causeways/graphs.md)
- [Research index](../../INDEX.md)
