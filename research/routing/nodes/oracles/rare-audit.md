---
id: "oracle-rare-audit"
title: "Independent replay and proof boundaries for the fifth cycle"
state: "S8"
track: "oracle"
status: "verified"
branch_budget_remaining: null
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["causeway-rare", "proof-rare-general", "proof-rare-local", "proof-rare-held", "hybrid-rare", "hybrid-bracket", "proof-stability", "proof-slow", "sea-rare-reports", "oracle-rare", "hybrid-standby"]
enables: []
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/RareClock.lean", "theorems": ["Routing.RareClock.deficit", "Routing.RareClock.jensen", "Routing.RareClock.harmonic", "Routing.RareClock.axes", "Routing.RareClock.grid", "Routing.RareClock.matched"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/RareLocal.lean", "theorems": ["Routing.RareLocal.offset_advance", "Routing.RareLocal.offset_scaled", "Routing.RareLocal.offset_next", "Routing.RareLocal.reduced", "Routing.RareLocal.loss_next", "Routing.RareLocal.U_next", "Routing.RareLocal.W_next", "Routing.RareLocal.Z_next", "Routing.RareLocal.H_next", "Routing.RareLocal.initial", "Routing.RareLocal.triangular", "Routing.RareLocal.transformed", "Routing.RareLocal.closed_form"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/RareReports.lean", "theorems": ["Routing.RareReports.dot_add", "Routing.RareReports.dot_scale", "Routing.RareReports.dot_upper", "Routing.RareReports.invariant", "Routing.RareReports.score_upper", "Routing.RareReports.propagate", "Routing.RareReports.averaged", "Routing.RareReports.iterate", "Routing.RareReports.roots", "Routing.RareReports.certificate", "Routing.RareReports.mass", "Routing.RareReports.components", "Routing.RareReports.report_invariant", "Routing.RareReports.flat_residual"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Hybrid/RareStandby.lean", "theorems": ["Routing.RareStandby.independent", "Routing.RareStandby.terminal_queues", "Routing.RareStandby.terminal_live", "Routing.RareStandby.common", "Routing.RareStandby.physical", "Routing.RareStandby.prices", "Routing.RareStandby.range_h", "Routing.RareStandby.edge", "Routing.RareStandby.telescope", "Routing.RareStandby.arbitrary", "Routing.RareStandby.cycle", "Routing.RareStandby.only_C", "Routing.RareStandby.all_C", "Routing.RareStandby.weighted_bound"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Hybrid/RareBracket.lean", "theorems": ["Routing.RareBracket.coefficients", "Routing.RareBracket.common_scale", "Routing.RareBracket.expand", "Routing.RareBracket.scale_pos", "Routing.RareBracket.feasible", "Routing.RareBracket.endpoints", "Routing.RareBracket.rescale", "Routing.RareBracket.monotone", "Routing.RareBracket.squeeze", "Routing.RareBracket.separation", "Routing.RareBracket.margins", "Routing.RareBracket.strict_signs", "Routing.RareBracket.eighth_bounds", "Routing.RareBracket.eighth_test", "Routing.RareBracket.slope_floor", "Routing.RareBracket.error_constant", "Routing.RareBracket.crossing"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/general.py", "command": "python scripts/experiments/general.py", "last_exit_code": 0}, {"path": "scripts/experiments/rare_local.py", "command": "python scripts/experiments/rare_local.py", "last_exit_code": 0}, {"path": "scripts/experiments/rare_certificate.py", "command": "python scripts/experiments/rare_certificate.py", "last_exit_code": 0}, {"path": "scripts/experiments/rare_oracle.py", "command": "python scripts/experiments/rare_oracle.py", "last_exit_code": 0}, {"path": "scripts/experiments/rare_held.py", "command": "python scripts/experiments/rare_held.py", "last_exit_code": 0}, {"path": "scripts/experiments/stability.py", "command": "python scripts/experiments/stability.py", "last_exit_code": 0}, {"path": "scripts/experiments/growing.py", "command": "python scripts/experiments/growing.py", "last_exit_code": 0}, {"path": "scripts/experiments/slow.py", "command": "python scripts/experiments/slow.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent replay and proof boundaries for the fifth cycle

A fresh reader received only the finished [entry](../../causeways/rare.md),
Lean sources, Python scripts and figures. The independent clean build
used Lean 4.19.0. The [audit list](../../lean/Audit/All.lean) and
[replay driver](../../scripts/verify.py) cover the earlier results too.
Both clean builds passed. Each replay ran 47 commands and checked 1,402
public Lean theorems and lemmas. The axiom audit found only the three
standard axioms allowed by the driver and zero proof placeholders.
The isolated reader independently reproduced the paired statistics by
replaying the slots. The integrated run also checked the graph, and
all 25 original TINA tests passed separately.

| Claim | Machine-checked part | Additional mathematical argument |
|---|---|---|
| [Fixed positive ages](../proofs/rare-general.md) | [RareClock](../../lean/Sea/RareClock.lean) · `matched` checks the finite squared bound. [Representative rows](../../scripts/experiments/general.py) check supports and slopes. | The state reduction, discounted fixed points and convergence on compact intervals. |
| [Local cost](../proofs/rare-local.md) | [RareLocal](../../lean/Sea/RareLocal.lean) · `closed_form` solves the finite recurrence. [Physical replay](../../scripts/experiments/rare_local.py) checks all horizons through 12 by interpolation. | Observation semantics, real normalization and exponential remainder bounds. |
| [Held cost](../hybrid/rare.md) | [Exact comparisons](../../scripts/experiments/rare_certificate.py) include every one of the 1,470 actions. [RareReports](../../lean/Sea/RareReports.lean) · `certificate` and `report_invariant` check propagation and all 64 report columns. | Reading the transition weights as the controller's information, Taylor inequalities and the real version of the propagation argument. |
| [Crossover](../hybrid/bracket.md) | [RareBracket](../../lean/Hybrid/RareBracket.lean) · `endpoints`, `strict_signs`, `crossing` check integer signs and implications. [Finite oracle](../../scripts/experiments/rare_oracle.py) checks horizons 4–39 and seven selected horizons through 1,600. | Alternating-series enclosure, mean value theorem and finite uniqueness. |
| [Paired outcomes](../proofs/stability.md) | [Word costs](../../lean/Hybrid/RareStandby.lean) · `arbitrary` and `only_C`, [response trees](../../scripts/experiments/rare_held.py) and [joint event weights](../../scripts/experiments/stability.py). | Coupling to isolated events and exclusion of asymptotically suboptimal responses. |
| [Growing delays](../proofs/slow.md) | [Single and double changes](../../scripts/experiments/growing.py) and [hidden third report](../../scripts/experiments/slow.py) check finite examples and rational brackets. | Counting possible dates, posterior calculation, uniform error and inversion of the limiting gap. |

## Corrections from review

* The entry specifies the two entire information classes and separately
  fixes the initial priority of the local rule for paired comparisons.
* The standby bound now includes the finite window correction. The
  example of a failure on A states what the held controller chooses.
* The proof outline retains the partial-report multiplier before
  averaging, labels both errors as centered and names the script for
  short horizons. It distinguishes the exact integer endpoint comparisons
  from the analytic bounds on exponentials.
* [H49–H54](../../HOOKS.md) record the reusable results outside the
  minimal packet checks. The [next questions](../../FRONTIER.md)
  include changing the number of relays and charging for reports.

The project does not claim an end-to-end Lean derivation. The
[receipt](../../.rising-sea/verification.json) records the toolchain,
axiom set, checksums and graph counts.

## Connected nodes

- Uses [When can a local sender lose more often and still deliver more?](../../causeways/rare.md)
- Uses [A limiting crossover for every fixed vector of positive report ages](../proofs/rare-general.md)
- Uses [Exact queue loss and its limit under rare redraws](../proofs/rare-local.md)
- Uses [An optimal response to isolated redraws at ages one, two and three](../proofs/rare-held.md)
- Uses [A finite error bound from all 1,470 action comparisons](../hybrid/rare.md)
- Uses [A certified interval for the scaled crossing](../hybrid/bracket.md)
- Uses [The held route wins more often even when recency loses fewer offers](../proofs/stability.md)
- Uses [An old third report can move the limiting crossing](../proofs/slow.md)
- Uses [Propagating error through reports with vanishing probability](../sea/rare-reports.md)
- Uses [Finite brackets through 1,600 epochs and a hidden-date test](rare.md)
- Uses [Why waiting on C minimizes the mean cost of leaving a dead mask](../hybrid/standby.md)
- [Research index](../../INDEX.md)
