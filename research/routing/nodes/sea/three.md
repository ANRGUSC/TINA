---
id: "sea-three"
title: "How much a held controller loses when a mask is redrawn"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-epoch", "sea-renewal"]
enables: ["proof-frozen", "proof-queue-epochs", "hybrid-standby", "sea-price-probe", "hybrid-pair-price"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Three.lean", "theorems": ["Routing.Three.eta", "Routing.Three.mass", "Routing.Three.repeat_bound", "Routing.Three.draw_bound", "Routing.Three.miss_total", "Routing.Three.first_total", "Routing.Three.held_bounds", "Routing.Three.held_first", "Routing.Three.Sender.faithful", "Routing.Three.Sender.copy", "Routing.Three.Sender.fresh", "Routing.Three.Sender.blind", "Routing.Three.Sender.certificate", "Routing.Three.fixed_checked"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# How much a held controller loses when a mask is redrawn

Consider three unit relays, an installation costing one offer and three slots per epoch. [Three.lean](../../lean/Sea/Three.lean) defines a local rule by its memory, transition, loss and one unit of accounting credit when the outgoing installed exit is blocked. That credit can be invisible to the policy. The only hypotheses of `Sender.Checked` concern the initial mask, a copy and a redraw.

For a held action use the [exact charge](epoch.md). Carry the free capacity of its three queues only on a completely blocked mask. On a copy of that mask, loss plus the old free capacity minus the new one is exactly three. On a redraw with at least one live exit, every chosen relay has weight 15 of failing while another works. Failure costs at least two offers. On the completely blocked event, the loss covers the new free capacity. This gives a redraw lower bound of 30 in units of $1/32$. With full knowledge at initialization the cost still covers 15, from A failing with another exit working.

A checked sender spends at most 22 units on the first epoch and at most 22 on a redraw, counting the change in its credit. On a copy its adjusted cost is zero or lower for a nonempty live set, and at most three otherwise. The joint potential adds its credit and the held free capacity. Theorem `Sender.certificate` gives $\delta=30-22=8$ and $I=22-15=7$ in [the general comparison](renewal.md). When the first command cannot see a new independent mask, `Sender.blind` saves 15 more units in the initial bound. A single redraw then pays for the entire initial disadvantage.

The fixed A, B, C priority sender satisfies these conditions by `fixed_checked`. The finite computation considers all 24 incoming route and queue pairs, all eight masks, and one repeat. The incoming state need never occur on an optimal path. In particular, perfect knowledge of the first mask and complete access to all earlier masks do not defeat the bound on long runs.

## Connected nodes

- Uses [What one held relay command costs](epoch.md)
- Uses [One copy inequality and one redraw inequality control every horizon](renewal.md)
- Enables [How many offers make a frozen report useful?](../proofs/frozen.md)
- Enables [When remembering the last exit test is optimal](../proofs/queue-epochs.md)
- Enables [Why waiting on C minimizes the mean cost of leaving a dead mask](../hybrid/standby.md)
- Enables [What the next queue test does to a price bound](price-probe.md)
- Enables [Charging a skipped test at the next return](../hybrid/pair-price.md)
- [Research index](../../INDEX.md)
