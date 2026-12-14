---
id: "proof-bipartite"
title: "Every finite bipartite neighborhood constraint occurs at capacity two"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-admission", "proof-geometry"]
enables: ["direct-flow"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Bipartite.lean", "theorems": ["Pressure.Bipartite.base_profile", "Pressure.Bipartite.left_peak", "Pressure.Bipartite.rank_coverage", "Pressure.Bipartite.admission_iff_hall", "Pressure.Bipartite.robust_iff_hall"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Every finite bipartite neighborhood constraint occurs at capacity two

Start from any finite bipartite graph. Give every queue two slots, put
unit-penalty edges from left to right according to incidence, and allow
direct exits with threshold one on the left and zero on the right.
The live base is one on the left, zero on the right. Close the exits.

For each group of left sources $S$, the extra space is exactly

$$r_B(S)=|S|+|N(S)|.$$

Each selected source unlocks its own second slot, and each distinct
neighbor contributes its first slot once. Give every left vertex one
request. Extra demand $d$ then fits precisely when $d(S)\le|N(S)|$ for
every $S$. Thus even these small queues express arbitrary finite set
coverage after accounting for the private slots. The familiar Hall
inequalities have an operational meaning here. They characterize both
existential admission and a guarantee against all relaxation orders
under adaptive source selection.

[Bipartite.lean](../../lean/Sea/Bipartite.lean) proves `rank_coverage`,
`admission_iff_hall` and `robust_iff_hall` directly for arbitrary
finite incidence lists. It does not assume a particular matching or
require a sender to target a chosen receiver.

## Connected nodes

- Uses [Exact admission against arbitrary legal transfer choices](admission.md)
- Uses [From distances to exact multi-source deliveries](geometry.md)
- Enables [Compute the optimum without enumerating source subsets](../direct/flow.md)
- [Research index](../../INDEX.md)
