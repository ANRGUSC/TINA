---
id: "oracle-cold"
title: "Independent build and reader review"
state: "S8"
track: "oracle"
status: "verified"
branch_budget_remaining: null
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["causeway-routing", "proof-work"]
enables: []
refuted_by: []
artifacts: {"lean": [{"path": "lean/Hybrid/Accounting.lean", "theorems": ["Diamond.window", "Diamond.budget"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/endpoints.py", "command": "python scripts/experiments/endpoints.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent build and reader review

This review covers the [cycle-one snapshot](https://github.com/ANRGUSC/TINA/tree/d6c0bee283e0f62cb78d18c188b11077a98eeb00/research/routing).

An independent reviewer received the [short guide](../../causeways/routing.md)
and the finished Lean and Python sources in isolation. The review covered
their internal consistency and reproducibility. It did not compare a
TinyOS build or hardware log against the model.

| Check | Finding |
|---|---|
| Fresh Lake build using Lean 4.19.0 | Passed without warnings |
| [Public theorem audit](../../lean/Audit/All.lean) | 199 declarations, only `propext`, `Quot.sound` and `Classical.choice` across the entire list |
| Independent executions | Five traces, exhaustive counterexamples, tandem packet replay, estimator test, network replay and endpoint accounting passed |
| Raw simulator output | Regrouping all 1,728 runs reproduced the 144 pooled rows |
| Recovery sensitivity | The two attempt-cost reversals were confirmed across 180 pooled comparisons |

The review prompted three clarifications. The small-source reversal uses
the always-retry instance. The probability weights specify rational laws.
A perfect estimate with a penalty of two can still leave two packets
resident if no new traffic arrives and the gate stays active.

The [verification driver](../../scripts/verify.py) rebuilds the project,
checks the permitted axiom set, replays every experiment and validates the
graph. The [endpoint calculation](../../scripts/experiments/endpoints.py)
checks the accounting in [Accounting.lean](../../lean/Hybrid/Accounting.lean),
`Diamond.window` and `Diamond.budget`, against every archived counter record.
Replaying the counters is evidence for a finite set of runs. It does not
establish that Python implements the Lean transition relation on every input.

## Connected nodes

- Uses [When does backpressure win on both metrics?](../../causeways/routing.md)
- Uses [Why a lower attempt ratio can coexist with more failures](../proofs/attempts.md)
- [Research index](../../INDEX.md)
