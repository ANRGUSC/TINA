---
id: "proof-timing"
title: "Deferring transfers can cost an unbounded factor"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-fixed", "proof-geometry"]
enables: ["oracle-fixed", "proof-residual", "causeway-graphs"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Timing.lean", "theorems": ["Pressure.FixedOrder.burst", "Pressure.Timing.base", "Pressure.Timing.peak", "Pressure.Timing.settled", "Pressure.Timing.immediate", "Pressure.Timing.separation"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Deferring transfers can cost an unbounded factor

For any $m\ge0$, take a center of capacity two with a unit edge to each
of $m$ leaves of capacity one. The center exit threshold is one. Leaf
exit thresholds are zero. Start at the live base, one packet at the
center and none elsewhere. Close the exits. Present $m+1$ identical
offers at the center.

* Without transfers between offers, only the first fits. Complete
  recovery delivers one packet and returns to the base.
* If transfers settle between offers, every choice of leaf works.
  Each of the first $m$ packets fills another leaf. The last fills the
  center. Recovery delivers $m+1$ and returns to the same base.

There is one source and no change in offer order. The separation is
purely a consequence of which service opportunities occur before admission.
See `Timing.settled` and `Timing.separation` in
[Timing.lean](../../lean/Sea/Timing.lean).

## Connected nodes

- Uses [Every prescribed order gets at least half the adaptive optimum](fixed-order.md)
- Uses [From distances to exact multi-source deliveries](geometry.md)
- Enables [Five million executions test the half guarantee and its limits](../oracles/fixed.md)
- Enables [Measure the cost of refusing before queues settle](residual.md)
- Enables [How much traffic fits during an outage?](../../causeways/graphs.md)
- [Research index](../../INDEX.md)
