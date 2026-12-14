---
id: "proof-rank"
title: "Usable storage is a coverage function of the sources"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-saturation"]
enables: ["proof-admission"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Rank.lean", "theorems": ["Pressure.rank_minimum", "Pressure.rank_submodular", "Pressure.rank_diminishing", "Pressure.rank_tight_iff"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Subset.lean", "theorems": ["Pressure.Input.subset_bound", "Pressure.Input.meet_mass"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Geometry.lean", "theorems": ["Pressure.coverage"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Usable storage is a coverage function of the sources

Take any internally stable starting state $x$ and keep exits closed.
A queue slot is a pair $(v,k)$ with $x_v<k\le C_v$. Mark it for source
$i$ if $k\le E_i(v)$, where $E_i$ is the least stable occupancy vector
full at $i$. Let $A_i$ be these marked slots. A slot can be marked by
many sources. For any group $S$ define

$$r_x(S)=\left|\bigcup_{i\in S} A_i\right|=\sum_v\max_{i\in S}(E_i(v)-x_v)^+.$$

An empty maximum contributes zero. This integer function is normalized,
monotone and submodular. In particular adding a source to a larger group
can provide fewer new slots. Two groups attain equality in the
submodularity inequality precisely when their common slots all have a
mark from a source common to both groups.

[Rank.lean](../../lean/Sea/Rank.lean) proves these facts and a second
interpretation of rank. It is the minimum additional mass of a stable
vector above $x$ that is full at every selected source.
[Subset.lean](../../lean/Sea/Subset.lean) turns that static minimum into
an upper bound on all legal histories. See [the admission proof](admission.md)
for attainability and [Geometry.lean](../../lean/Sea/Geometry.lean) for
the coverage formula.

This is the classical coverage construction of a transversal discrete
polymatroid. Each slot lists the sources for which it is marked, with
empty lists discarded. Compare Herzog and Hibi, [Discrete Polymatroids,
Theorem 8.3](https://arxiv.org/pdf/math/0307236). The routing question
is whether actual pressure moves realize the integer points and how
the order of those moves affects feasibility. Assigning marks statically
does not direct a packet along a chosen path.

## Connected nodes

- Uses [Exact storage before the first loss on a directed graph](saturation.md)
- Enables [Exact admission against arbitrary legal transfer choices](admission.md)
- [Research index](../../INDEX.md)
