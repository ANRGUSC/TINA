---
id: "oracle-spare-audit"
title: "Independent replay of the waiting rules and price thresholds"
state: "S8"
track: "oracle"
status: "verified"
branch_budget_remaining: null
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["causeway-spare", "proof-spare-joint", "oracle-spare-policy", "oracle-spare"]
enables: []
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/HiddenTen.lean", "theorems": ["Routing.HiddenTen.shadow", "Routing.HiddenTen.marks", "Routing.HiddenTen.supports", "Routing.HiddenTen.relaxed", "Routing.HiddenTen.fixed", "Routing.HiddenTen.mixed", "Routing.HiddenTen.either_failure", "Routing.HiddenTen.search", "Routing.HiddenTen.interpolate", "Routing.HiddenTen.floor_five_quarters", "Routing.HiddenTen.at_five_quarters", "Routing.HiddenTen.floor_six_fifths", "Routing.HiddenTen.at_six_fifths", "Routing.HiddenTen.announced", "Routing.HiddenTen.announced_floor", "Routing.HiddenTen.flag_gap"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/SparePrice.lean", "theorems": ["Routing.SparePrice.bounded", "Routing.SparePrice.probe", "Routing.SparePrice.batch", "Routing.SparePrice.fresh", "Routing.SparePrice.short_rows", "Routing.SparePrice.ten_rows", "Routing.SparePrice.up_to_nine", "Routing.SparePrice.floor_short", "Routing.SparePrice.at_ten", "Routing.SparePrice.floor_ten"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/SpareJoint.lean", "theorems": ["Routing.SpareJoint.signed", "Routing.SpareJoint.sign", "Routing.SpareJoint.expansion", "Routing.SpareJoint.increasing", "Routing.SpareJoint.late", "Routing.SpareJoint.chord", "Routing.SpareJoint.choice", "Routing.SpareJoint.saving", "Routing.SpareJoint.necessary", "Routing.SpareJoint.threshold"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/spare_policy.py", "command": "python scripts/experiments/spare_policy.py", "last_exit_code": 0}, {"path": "scripts/experiments/spare_frontier.py", "command": "python scripts/experiments/spare_frontier.py", "last_exit_code": 0}, {"path": "scripts/experiments/spare_joint.py", "command": "python scripts/experiments/spare_joint.py", "last_exit_code": 0}, {"path": "scripts/experiments/spare_plot.py", "command": "python scripts/experiments/spare_plot.py", "last_exit_code": 0}, {"path": "scripts/experiments/spare_plateau.py", "command": "python scripts/experiments/spare_plateau.py", "last_exit_code": 0}, {"path": "scripts/experiments/spare_oracle.py", "command": "python scripts/experiments/spare_oracle.py", "last_exit_code": 0}, {"path": "scripts/experiments/held_spare.py", "command": "python scripts/experiments/held_spare.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent replay of the waiting rules and price thresholds

A separate reader received the [ten-slot proof](../../causeways/spare.md), Lean files, scripts and the supporting figures. The copy excluded development logs, earlier attempts, research notes and build products. The replay started with a clean build and axiom inspection of 1,638 declarations. After the last joint comparison was added, an incremental build passed all 1,648. Both used Lean 4.19.0 and reported only `Classical.choice`, `Quot.sound` and `propext`, with no placeholders. The reader replayed all 78 earlier experiment commands plus the [figure](../../scripts/experiments/spare_plot.py) and [joint threshold](../../scripts/experiments/spare_joint.py). The [project verification](../../scripts/verify.py) runs the full set from one command and the [receipt](../../.rising-sea/verification.json) records hashes of the outputs.

## What the reader reproduced

The reader implemented the four policies from prose using exact rational arithmetic, independently of the calculator. Across nine epoch lengths, six label orders and four policies, all 216 cases recovered the matching feasibility on $AB,BC$, the completion frequencies, omissions, packet cost and applicable price mixtures. The proof now states the initial and tie choices, distinguishes a full opening from an opening that leaves a spare, and explains why only one of the ten-slot supporting lines needs the hidden-change argument.

For reproducible independent implementations in this tree, use the following checks.

| Check | Input and scope |
|---|---|
| [Policy replay](spare-policy.md) | 67 schedules on 2,634 labelled states, with 106,440 state and mask combinations. The policy only receives observations available to the queue sender. |
| [Independent optimization](spare.md) | 36 supporting lines on 17 hidden-clock cases, 12 more with monitors and an announced-redraw control. Optimizes one-epoch deviations on small state spaces. |
| [Report age](../proofs/spare-plateau.md) | 13,608 packet checks on 2,268 pending command histories and 28,152 protected-matching checks across 584 graphs. |
| [Joint advantage](../proofs/spare-joint.md) | Rational enclosures at both ends of the proposed threshold and a grid of 405 common report ages. |

## What is proved where

[HiddenTen](../../lean/Causeway/HiddenTen.lean) checks the relations between counts, corner equations, lower lines and optimal mixtures. [SparePrice](../../lean/Causeway/SparePrice.lean) checks finite inequalities in a test-tree framework. [SpareJoint](../../lean/Causeway/SpareJoint.lean) checks the simultaneous strict comparison on a common scale. The auxiliary models and lemmas are indexed in [the reusable results](../../HOOKS.md).

The stochastic conditioning, representation of arbitrary policies by counts, existence of the claimed queue realizations and limiting transitions rely on written proofs. Finite checks test the formulas and their implementations. No script or Lean theorem asserts that an arbitrary deployed routing stack meets these hypotheses.

## Connected nodes

- Uses [Why the best use of a spare relay changes at ten slots](../../causeways/spare.md)
- Uses [When one queue policy beats every eligible held policy on both measures](../proofs/spare-joint.md)
- Uses [Replaying the queue schedules on labelled relays](spare-policy.md)
- Uses [A hidden redraw changes the first corner of the one-spare boundary](spare.md)
- [Research index](../../INDEX.md)
