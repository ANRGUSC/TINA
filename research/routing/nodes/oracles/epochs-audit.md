---
id: "audit-epochs"
title: "Independent checks of the all-horizon comparisons"
state: "S8"
track: "oracle"
status: "verified"
branch_budget_remaining: null
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["causeway-epochs", "oracle-epochs", "proof-epoch-compare"]
enables: []
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/Epochs.lean", "theorems": ["Routing.Epochs.optimal_odds", "Routing.Epochs.redraw_advantage"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/compare_epochs.py", "command": "python scripts/experiments/compare_epochs.py", "last_exit_code": 0}, {"path": "scripts/experiments/epoch_oracle.py", "command": "python scripts/experiments/epoch_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent checks of the all-horizon comparisons

The cold review used an isolated copy of the [short guide](../../causeways/epochs.md), Lean sources, Python programs and figures. It excluded development notes and the longer mathematical arguments. A clean Lean 4.19.0 build passed. The [audit](../../lean/Audit/All.lean) printed the axioms of 1,293 distinct public theorem or lemma declarations, with no placeholders and only `Classical.choice`, `Quot.sound` and `propext`. The 34 original replay commands passed there and the [comparison calculator](../../scripts/experiments/compare_epochs.py) passed as the 35th check. The [verification driver](../../scripts/verify.py) includes all 35.

The reader asked for a distinction between fixing a monitoring law and fixing a realized history. The updated guide makes this distinction, defines the signs of both potential terms, explains why the replacement prefix is itself a chain and gives the report ages used for the memory result.

## Separate checks

* The [exhaustive nine-offer solver](epoch-oracle.md) uses unmerged observation histories. It recovers the five exact held values used as controls by the [longer solver](../proofs/horizon.md). Separate review code matched all 25,680 command and report branches of the 1,070-state representation against the [490-state representation](../proofs/epoch-memory.md). The 3,210 immediate loss polynomials agreed at four distinct arguments. On a separate 490-state calculation the full delivery, attempt and rejection triples agreed for all three held objectives at one, two, three, four and 32 epochs, with $p=1/2$.
* Independent propagation recovered the six-probability checks at two, three and four epochs around the recency threshold. A separate joint-state enumeration recovered the two [exponential moment bounds](../proofs/tail.md).
* At 32 epochs and copy probability $1/2$, a separate slot-based calculation found local losses of 10.95051 and tail rejections of 1.96435 in expectation. With all past masks revealed the held minima were 23.39907 and 11.31704, respectively. For the signed residual $3\mathbb E T-10\mathbb E Y$ the corresponding values were $-38.70112$ and $+5.03415$. These checks corroborate [the three inequalities](../proofs/efficiency.md). The [worked example](../proofs/compare.md) imposes the actual mixed-age restrictions, hence its weaker held performance.
* An additional review caught two experiment summaries that were human-readable text. They now emit JSON so the verifier can hash and compare their results. The root project's 25 unit tests also passed.

The checks above describe the independent review. The durable reruns use the linked programs and Lean proofs. The monitoring coupling, posterior argument, continuity and asymptotic reasoning are mathematical arguments in the proof notes. No experiment uses a field trace.

## Connected nodes

- Uses [When does local routing beat the best held route?](../../causeways/epochs.md)
- Uses [Nine-offer checks of report memory and queue rules](epoch-oracle.md)
- Uses [For these report ages, the fourth epoch changes the cost ranking](../proofs/compare.md)
- [Research index](../../INDEX.md)
