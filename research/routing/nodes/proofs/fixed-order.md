---
id: "proof-fixed"
title: "Every prescribed order gets at least half the adaptive optimum"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-deficit", "proof-interruptions", "refuted-word"]
enables: ["oracle-fixed", "proof-timing", "proof-residual", "causeway-graphs"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/FixedOrder.lean", "theorems": ["Pressure.fixed_order_exists", "Pressure.FixedOrder.record", "Pressure.FixedOrder.refined", "Pressure.FixedOrder.half", "Pressure.FixedOrder.release", "Pressure.Fork.base", "Pressure.Fork.sharp"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Every prescribed order gets at least half the adaptive optimum

Start at any stable $x$ with exits closed. Accept whenever the source has
room, settle fully between successive offers, and keep going after a refusal.
Let $A$ be the number accepted. Let $R$ be the sources ever refused and
$A_R$ the admissions from these same sources. Compare with the best
possible reordering of the same batch. Then

$$\mathrm{OPT}+A_R\le 2A.$$

The final stable vector $y$ dominates every earlier stable vector. A
transfer crossing a stable lower bound would have to be legal at the bound.
Every previously refused source therefore remains full. By the least
stable cover property, $r_x(R)\le |y|-|x|=A$. Any competitor accepts at
most this rank from $R$ and at most $A-A_R$ from its complement.
Starting at the live base $B$ transfers the bound to departures on
complete recovery.

[FixedOrder.lean](../../lean/Sea/FixedOrder.lean) proves existence,
the endpoint record, the refined inequality and recovery. `Fork.sharp`
proves that no larger universal fraction holds for an arbitrary order.
With capacities $(2,1,1)$, unit edges from 0 to 1 and 2, and base
$(1,0,0)$, offer 0 then 1. An adversary can move into 1, so that the
second request is refused. Offering 1 first forces the other transfer
and serves both. The best order chosen in advance may be much better
than the worst order.

## Connected nodes

- Uses [The most overloaded source group certifies minimum loss](deficit.md)
- Uses [The gradient returns after arbitrary interruptions](interruptions.md)
- Uses [A fixed source order need not realize a feasible demand](../friction/fixed.md)
- Enables [Five million executions test the half guarantee and its limits](../oracles/fixed.md)
- Enables [Deferring transfers can cost an unbounded factor](timing.md)
- Enables [Measure the cost of refusing before queues settle](residual.md)
- Enables [How much traffic fits during an outage?](../../causeways/graphs.md)
- [Research index](../../INDEX.md)
