---
id: "sea-information"
title: "Two limits on information advantages"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-15"
depends_on: ["sea-capacity", "proof-order"]
enables: ["hybrid-recovery", "causeway-routing", "anchor-controller", "sea-decisions"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Information.lean", "theorems": ["Routing.Information.distribution", "Routing.Information.normalizer", "Routing.Information.no_history_advantage", "Routing.Information.metrics_tie", "Observation.simulation", "Observation.retain_live"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Two limits on information advantages

[Information.lean](../../lean/Sea/Information.lean) addresses the quantifier
“always” at two different levels.

### No predictive information

Exactly one of two links works in each slot, independently and uniformly.
A policy can depend arbitrarily on the entire past history of correct link
identities. It must attempt one link each slot and cannot see the current bit.
For a fixed initial state and private seed this includes decisions based on
the induced queue, ACKs, old snapshots and its own preceding actions.

`Routing.Information.distribution` shows that the full hit/failure word has
the law of independent fair bits under **every** such policy. For each
possible past a decision can only permute two equally weighted children.
Induction therefore gives the same sum for any natural-valued observable,
including indicators of individual words. Normalize by $2^L$.
`Routing.Information.metrics_tie` instantiates this result with rejections,
deliveries and attempts of the finite queue for any capacity. There is no
universal strict advantage against even a fixed parent on this class.
This is equality in distribution, not equality of paired sample paths.
Skipping or observing the current channel belongs to a different class.

### Preserving the live signal

`Observation.retain_live` concerns a broader observer retaining the live
observation. On an arbitrary controlled transition system, any policy on
the smaller observation has one copy on the richer observation obtained
by composition with the projection. Induct on external inputs to get
pathwise equality of state at every horizon. Include memory, queues and
cost counters in state. The same copy works for all inputs. The result
requires a common action set and transition function, so any extra delay or
cost charged for gathering the additional information matters.

## Connected nodes

- Uses [How a missed slot becomes a loss](capacity.md)
- Uses [The flip threshold survives every finite buffer size](../proofs/general-order.md)
- Enables [What wakes a held queue after interference clears?](../hybrid/recovery.md)
- Enables [When does backpressure win on both metrics?](../../causeways/routing.md)
- Enables [Five mixed-age routing examples](../../anchors/controller.md)
- Enables [What is a complete transcript worth?](decisions.md)
- [Research index](../../INDEX.md)
