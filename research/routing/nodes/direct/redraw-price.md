---
id: "direct-redraw-price"
title: "The cost of the first redraw repeats unchanged"
state: "SD"
track: "direct"
status: "refuted"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-equal"]
enables: []
refuted_by: ["oracle-rare"]
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/rare_oracle.py", "command": "python scripts/experiments/rare_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# The cost of the first redraw repeats unchanged

It would be convenient to price each redraw at the expected cost of the
first and multiply by the expected count. This would predict a straight
line for the expected gap in the limit. The [four-row calculation](../proofs/equal.md)
disproves this even when all three reports have age one. Measured in
drops, the first two marginal changes are $215/256$ and $14365/16384$.
The difference is $605/16384$. A Poisson count of events preserves
this difference as the second derivative at zero.

A related proposal optimizes the three commands after a redraw and
uses that price even when no redraw flag arrives. From a full dead
mask at ages $(1,2,3)$, the best aligned triple costs $91/32$. With
a uniformly hidden date one must pay at least $(102-11/N)/32$ for
$N$ consecutive candidate dates, strictly more for $N>1$.
The [independent enumeration](../../scripts/experiments/rare_oracle.py)
checks both counterexamples.

## Connected nodes

- Uses [Four occupancy counts when all report ages agree](../proofs/equal.md)
- Refuted by [Finite brackets through 1,600 epochs and a hidden-date test](../oracles/rare.md)
- [Research index](../../INDEX.md)
