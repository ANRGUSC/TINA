---
id: "proof-controller-cases"
title: "Five controller examples on a directed graph"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-controller", "proof-posterior", "oracle-burst", "proof-simulation"]
enables: ["proof-age-schedule"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/ObservationCases.lean", "theorems": ["ControllerExamples.graph_lag", "ControllerExamples.score_exact", "ControllerExamples.pair_values", "ControllerExamples.equal_means", "ControllerExamples.distinct_choices", "ControllerExamples.equal_age_case", "ControllerExamples.equal_age_order", "ControllerExamples.shared_posterior", "ControllerExamples.shared_reversal", "ControllerExamples.fifo_choices"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "anchors/scripts/mixed_anchors.py", "command": "python anchors/scripts/mixed_anchors.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Five controller examples on a directed graph

All five [worked observations](../../anchors/controller.md) use the same directed control graph. [ObservationCases.lean](../../lean/Causeway/ObservationCases.lean) derives the phases and delays from the graph, then evaluates costs with integer likelihoods. Its `ControllerExamples` theorems are printed in the [complete axiom audit](../../lean/Audit/All.lean).

| Check | Lean result |
|---|---|
| All four phases and all reporters | `graph_lag`, `score_exact` |
| Equal means, unequal optimum | `pair_values`, `equal_means` |
| Three distinct decisions | `distinct_choices` |
| A plug-in optimum with nonzero prediction error | `equal_age_case`, `equal_age_order` |
| One common process, reversal under correct conditioning | `shared_posterior`, `shared_reversal` |
| Arrival offsets in a FIFO | `fifo_choices` |

The [independent enumeration](../oracles/age.md) also checks phase changes in related examples. The scores concern one committed packet. The [separate burst test](../oracles/burst.md) uses tail loss and paid attempts.

## Connected nodes

- Uses [Five mixed-age routing examples](../../anchors/controller.md)
- Uses [When every possible route pays for missing information](posterior.md)
- Uses [Independent replay of optimal delayed service](../oracles/burst.md)
- Uses [When can one report simulate another?](simulation.md)
- Enables [A mixed-age guarantee on actual packet schedules](ages.md)
- [Research index](../../INDEX.md)
