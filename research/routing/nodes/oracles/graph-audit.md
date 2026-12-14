---
id: "oracle-graph-review"
title: "Independent build and reading of the graph results"
state: "S8"
track: "oracle"
status: "verified"
branch_budget_remaining: null
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["causeway-graphs", "oracle-priority"]
enables: []
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Geometry.lean", "theorems": ["Pressure.warm_optimum"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Residual.lean", "theorems": ["Pressure.Input.residual_finite"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/Separation.lean", "theorems": ["Pressure.Line.simultaneous"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/valuecheck.py", "command": "python scripts/experiments/valuecheck.py", "last_exit_code": 0}, {"path": "anchors/scripts/graph_anchors.py", "command": "python anchors/scripts/graph_anchors.py", "last_exit_code": 0}, {"path": "scripts/flowplan.py", "command": "python scripts/flowplan.py --self-check", "last_exit_code": 0}, {"path": "scripts/experiments/paths.py", "command": "python scripts/experiments/paths.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent build and reading of the graph results

A fresh reviewer received the [graph guide](../../causeways/graphs.md)
and the finished Lean and Python artifacts in isolation. The reviewer
used Python 3.12.16 and the pinned Lean 4.19.0 toolchain.

| Check | Observation |
|---|---|
| Fresh Lake build and [public audit](../../lean/Audit/All.lean) | All 583 public declarations passed. There were no warnings or placeholders. Dependencies across the list were `Classical.choice`, `Quot.sound` and `propext`. |
| Independent replay | All 16 commands in the [driver](../../scripts/verify.py) passed, including the final [priority check](../../scripts/experiments/valuecheck.py) with 237,400 residual comparisons. The repository check handles graph metadata separately. |
| Two queues | Of 21 cold offers, 20 fit, 14 exit and six remain. The next 15 offers deliver 14. The earlier ungated final drain gives 20. |
| Competing demands | The 50-source planner certified the subset deficit of 25. Both transfer orders in the warm triangle delivered six, choosing different source orders. |
| Transmission counts | At 32 queues the FIFO replay delivered 496 of the current offers plus 528 residents. With only 64 live frames, both eager and pressure delivered 64. |

The revised guide specifies the starting states, the timing of the final
settlement, and how to recompute the remaining rank. It distinguishes
the cold and warm triangle, the two tandem endpoints and the frozen
line comparator. The review checks the correspondence of the guide to
these models. It does not validate radio traces or a TinyOS implementation.

For the main interfaces see [Geometry](../../lean/Sea/Geometry.lean),
[Residual](../../lean/Sea/Residual.lean) and
[Separation](../../lean/Causeway/Separation.lean). Reproduce the
[examples](../../anchors/scripts/graph_anchors.py),
[50-source calculation](../../scripts/flowplan.py) and
[FIFO replay](../../scripts/experiments/paths.py) independently.

## Connected nodes

- Uses [How much traffic fits during an outage?](../../causeways/graphs.md)
- Uses [Direct checks of priorities and the retry correction](priority.md)
- [Research index](../../INDEX.md)
