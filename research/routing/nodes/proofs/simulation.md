---
id: "proof-simulation"
title: "When can one report simulate another?"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-decisions", "oracle-age"]
enables: ["proof-controller-cases"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/DecisionGarble.lean", "theorems": ["Routing.Decision.Garbling.simulate", "Routing.Decision.Garbling.gap", "Routing.Decision.Garbling.bound", "Routing.Decision.Garbling.tie_iff", "Routing.Decision.Garbling.strict_iff", "Routing.Decision.Sample.no_projection", "Routing.Decision.Sample.prediction"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# When can one report simulate another?

A loss may depend only on a target $Z$, such as current exit conditions. A randomized map $K(y,h)/D$ with row sums one can certify that $Y$ is at least as useful as $H$ for **every target-dependent loss**. Write $M_H(h,z)$ and $M_Y(y,z)$ for the joint weights. The test is

$$
D\,M_H(h,z)=\sum_y K(y,h) M_Y(y,z),\qquad D>0.
$$

The simulated history and target then have the right joint law. Running an old policy on that simulated history reproduces its loss. The new optimal rule does at least as well. For a given loss the two optima tie precisely when each old history $h$ has an action minimizing every positive new class score with $K(y,h)>0$.

For a stationary fair binary process flipping independently with probability $1/4$ per step, the sample one slot old cannot reconstruct the actual sample two slots old. Flipping the newer sample with probability $1/4$ does reproduce the older sample’s joint distribution with the current state. Minimum prediction error falls from $12/32$ to $8/32$.

[DecisionGarble.lean](../../lean/Sea/DecisionGarble.lean) proves `Garbling.simulate`, `Garbling.gap`, `Garbling.bound`, `Garbling.tie_iff` and `Garbling.strict_iff`. `Sample.reverseStep`, `Sample.no_projection` and `Sample.prediction` check the example.

## Connected nodes

- Uses [What is a complete transcript worth?](../sea/decisions.md)
- Uses [Common walks, discarded samples and correlated exits](../oracles/age.md)
- Enables [Five controller examples on a directed graph](controller-cases.md)
- [Research index](../../INDEX.md)
