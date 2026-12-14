---
id: "proof-distance"
title: "Exactly how much burst traffic can a graph absorb?"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-15"
depends_on: ["proof-walks", "proof-cycles"]
enables: ["oracle-distance", "proof-line", "proof-capacity-jump", "proof-geometry", "causeway-graphs", "sea-telemetry"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Distance.lean", "theorems": ["Pressure.Peak.uniform", "Pressure.Base.uniform", "Pressure.service_uniform", "Pressure.service_uniform_increment", "Pressure.withinCapacity_iff"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Monotone.lean", "theorems": ["Pressure.service_mass", "Pressure.Expansion.service_mono", "Pressure.service_pos_iff_walk"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Exactly how much burst traffic can a graph absorb?

Suppose every queue has $C$ slots. Give each directed edge its positive
integer pressure penalty and each exit its nonnegative threshold.
For each vertex $v$, let $a_v$ be the shortest cost from source $s$ to $v$
and $b_v$ the shortest cost from $v$ to any exit, including its threshold.
Put $D_v=a_v+b_v$, infinite if either part is missing. The walk through
$v$ may revisit a vertex.

With $(z)^+=\max(z,0)$ the forward and reverse profiles are
$E_v=(C-a_v)^+$ and $B_v=\min(C,b_v)$. Forward clipping never discards
a useful alternative under uniform capacity. A reverse label that reaches
$C$ cannot reduce the base at any predecessor. Consequently the warm
burst limit and the marginal gain from increasing **every** buffer by one are

$$W(C)=\sum_v(C-D_v)^+,\qquad W(C+1)-W(C)=\#\{v:D_v\le C\}.$$

Subtract the formula termwise. The equality case matters. At one slot
above the cheapest source-to-exit cost, every vertex on at least one
cheapest route contributes one, even if the routes overlap. Subsequent
increments count vertices on progressively more expensive walks.
See `service_uniform` and `service_uniform_increment` in
[Distance.lean](../../lean/Sea/Distance.lean). This is a count per complete
load and recovery. A cheap walk need not support rapid service under a clock.

With heterogeneous capacities, use [clipped walks](walks.md).
[Monotone.lean](../../lean/Sea/Monotone.lean) proves that enlarging buffers
and adding alternatives with equal or lower penalties cannot lower service.
Positive service is equivalent to an outlet walk whose cost is below
source capacity and whose remaining cost at each later vertex is strictly
below its capacity. A full bottleneck can defeat mere connectivity.

## Connected nodes

- Uses [Two directed walks certify the storage at a vertex](walks.md)
- Uses [Every warm burst has the same service limit](cycles.md)
- Enables [Independent distance and capacity checks](../oracles/geometry.md)
- Enables [An unbounded gap on a single path](line.md)
- Enables [One receiver slot can unlock arbitrarily many deliveries](bottleneck.md)
- Enables [From distances to exact multi-source deliveries](geometry.md)
- Enables [How much traffic fits during an outage?](../../causeways/graphs.md)
- Enables [Which measurements can influence this command?](../sea/telemetry.md)
- [Research index](../../INDEX.md)
