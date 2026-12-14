---
id: "proof-geometry"
title: "From distances to exact multi-source deliveries"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-deficit", "proof-distance", "proof-interruptions"]
enables: ["direct-plan", "proof-bipartite", "proof-timing", "causeway-graphs"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Geometry.lean", "theorems": ["Pressure.Input.release", "Pressure.geometric_rank", "Pressure.geometry_iff", "Pressure.geometry_robust", "Pressure.warm_optimum"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# From distances to exact multi-source deliveries

Start at $B$ and close the exits. Let $D_i(v)$ be the cost of a cheapest
walk from $i$ through $v$ to an exit including the exit threshold.
At uniform capacity $C$ the rank of a group $S$ is

$$r_B(S)=\sum_v\max_{i\in S}(C-D_i(v))^+.$$

Missing walks and empty groups contribute zero. Each term counts
distinct slots at that queue usable by at least one member. Choosing the
largest individual contribution avoids counting shared slots more than
once. Substitute this rank into the maximum-deficit formula and subtract
the resulting loss from total demand. This gives the maximum number of
deliveries after complete recovery on **any finite directed graph**, even
when the internal order of serial transfers is adversarial. The controller
may choose the next source after each complete relaxation.

For unequal capacities the same delivery conclusion holds using clipped
peaks and the live base. Starting at $B$ matters. An empty network may
keep a new gradient instead of releasing its whole admission count.
`Input.release` proves return for every accepted history from $B$.
`warm_optimum` in [Geometry.lean](../../lean/Sea/Geometry.lean) combines
an optimal batch, a tight group, a physical realization with full-queue
refusals, and exact recovery. `geometry_robust` gives the distance
criterion against arbitrary transfers.

## Connected nodes

- Uses [The most overloaded source group certifies minimum loss](deficit.md)
- Uses [Exactly how much burst traffic can a graph absorb?](distance.md)
- Uses [The gradient returns after arbitrary interruptions](interruptions.md)
- Enables [Plan a burst on your own graph](../direct/plan.md)
- Enables [Every finite bipartite neighborhood constraint occurs at capacity two](hall.md)
- Enables [Deferring transfers can cost an unbounded factor](timing.md)
- Enables [How much traffic fits during an outage?](../../causeways/graphs.md)
- [Research index](../../INDEX.md)
