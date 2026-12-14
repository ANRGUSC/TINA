---
id: "direct-bypass"
title: "A route change has to beat the next admission"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["sea-capacity", "oracle-recovery"]
enables: ["oracle-search", "hybrid-estimator"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/Burst.lean", "theorems": ["Routing.Burst.exact_threshold", "Routing.Burst.switched_counts", "Routing.Burst.stuck_counts"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# A route change has to beat the next admission

A path is blocked for $L$ slots and another works throughout. Offer one packet
at the start of each slot to a queue of capacity $K$. The fixed route fails all
$L$ times. An alternative incurs $d<L$ failures, then switches permanently.
Drain both afterward. In [Burst.lean](../../lean/Causeway/Burst.lean),
$k=K-1$ and $r=L-d-1$. Lean uses natural subtraction for positive parts.

| Count | Fixed | Switch |
|---|---:|---:|
| Drops | $(L-K)^+$ | $(d+1-K)^+$ |
| Deliveries | $\min(L,K)$ | $L-(d+1-K)^+$ |
| Failed attempts | $L$ | $d$ |

By the prefix identity, it is the misses before the last offer that matter.
The new route handles $r+1$ packets before drain. Its first success can free
space only for the next offer. Thus **both metrics improve exactly when**
$K<L$ **and** $d+1<L$. The attempt ratio alone always improves when $d<L$,
because failures fall and deliveries cannot fall. With no switch during the
burst both traces are identical. These are `Routing.Burst.exact_threshold`
and its two count lemmas. The delay is an input here. The result does not
establish any protocol's reaction time.

## Connected nodes

- Uses [How a missed slot becomes a loss](../sea/capacity.md)
- Uses [Independent recovery of all five anchors](../oracles/recovery.md)
- Enables [Independent search over schedules and information sets](../oracles/search.md)
- Enables [Deriving a reaction lag from live link feedback](../hybrid/estimator.md)
- [Research index](../../INDEX.md)
