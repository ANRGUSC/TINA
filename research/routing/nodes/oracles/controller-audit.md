---
id: "audit-controller"
title: "Independent checks of mixed reporting and reconfiguration"
state: "S8"
track: "oracle"
status: "verified"
branch_budget_remaining: null
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["causeway-controller", "oracle-calendar", "oracle-age", "oracle-burst", "proof-polynomial"]
enables: []
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/RemoteControl.lean", "theorems": ["Routing.Telemetry.joint_win"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/Persistence.lean", "theorems": ["ControllerExamples.Persistence.decimal_brackets"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/persistence.py", "command": "python scripts/experiments/persistence.py", "last_exit_code": 0}, {"path": "scripts/experiments/curves.py", "command": "python scripts/experiments/curves.py --verify-plot", "last_exit_code": 0}, {"path": "scripts/review.py", "command": "python scripts/review.py --self-check", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent checks of mixed reporting and reconfiguration

The cold review used an isolated copy of the controller guide, Lean sources, Python programs and generated figure. It did not use proof-development notes. Python 3.12.16 ran with assertions enabled. The clean Lean 4.19.0 build passed. The [audit](../../lean/Audit/All.lean) printed the dependencies of 1,049 distinct public theorem or lemma declarations. The only axioms used were `Classical.choice`, `Quot.sound` and `propext`. There were no placeholders or warnings.

All 24 [replay commands](../../scripts/verify.py) succeeded in the isolated copy, including the archived simulation check and exact SVG reproduction. The review matched the figure to the three thresholds and the eight-slot table to its rational counts. The controller guide now states the initial conditions and event order, the limits on sensor dependencies, the active-policy restriction for pooled cost, and the difference between a five-minute break-even fee and the immediate advantage given future reviews.

## Separate checks of the main claims

- [Observation cases](../proofs/controller-cases.md) recover all five timestamp examples on a directed graph. The [walk oracle](age.md) checks 76,740 feasible cost assignments on a fixed seven-arc template. Its counterexamples show why mean age and pairwise route agreement can mislead.
- [Queue replay](burst.md) checks all 1,078 small profile and capacity cases, including idling for the drop objective. The [calendar oracle](calendar.md) independently checks 2,550 calendar cases and 3,043 switching decisions, including 405 ties.
- A separate direct packet replay reproduced the 44 pairs of expected deliveries and attempts for eleven controls at $p=0,31/32$ under both change prices. A second calculation using direct history probabilities and a rational polynomial fit checked all 4,608 leaves of the two-stage delayed decision. The sign bounds and crossing brackets agreed. The four-case policy was independently evaluated at six values of $p$, including both endpoints. These were independent review checks. The durable reproduction is [relay_hold.py](../../scripts/experiments/relay_hold.py) and [persistence.py](../../scripts/experiments/persistence.py).

## Limits

The numerical history tables are generated outside Lean. The [interval proof](../proofs/polynomial.md) identifies which steps are algebraic theorems, which use exact Python evaluation and where continuity is used. The parameter crosses three metrics at different points. Comparing only the best pooled costs can conceal very poor service. None of these checks supplies an interference law measured on hardware.

## Connected nodes

- Uses [What can an optimal controller recover from old reports?](../../causeways/controller.md)
- Uses [Independent checks of holds, charges and forecast reversals](calendar.md)
- Uses [Common walks, discarded samples and correlated exits](age.md)
- Uses [Independent replay of optimal delayed service](burst.md)
- Uses [Certifying a policy comparison on a whole interval](../proofs/polynomial.md)
- [Research index](../../INDEX.md)
