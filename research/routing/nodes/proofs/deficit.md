---
id: "proof-deficit"
title: "The most overloaded source group certifies minimum loss"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-admission"]
enables: ["proof-geometry", "proof-priority", "proof-fixed", "proof-residual"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Deficit.lean", "theorems": ["Pressure.feasible_split", "Pressure.rejection_bound", "Pressure.minimum_rejection", "Pressure.rejection_iff", "Pressure.optimal_tail_full", "Pressure.optimal_tail_drop"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# The most overloaded source group certifies minimum loss

Keep the same stable start, closed exits and freedom to choose source
order. Drop a unit only if its source is full. Then the fewest refusals
over a batch, including against adversarial transfer choices between
offers, is exactly

$$L^*(d)=\max_{S\subseteq V}\bigl(d(S)-r_x(S)\bigr)^+.$$

One source group witnesses this many missing places. A matching
execution handles all other requests. Every policy faces the lower bound
since at most $r_x(S)$ requests from $S$ fit in any history.

Select requests one by one, adding a request to the kept batch whenever
the resulting subset inequalities hold. When a request cannot be added,
a tight group contains its source. The union of tight groups remains tight
by submodularity. Adding a later feasible request preserves that union's
tightness. Thus a single final tight group contains all discarded requests
and proves the matching lower bound. This is the selection phase.
Now use the adaptive admission theorem on the kept batch.

After the last relaxation, every remaining request finds its source full.
Otherwise an extra acceptance would violate optimality. Offering those
requests realizes actual refusals without changing the state. The schedule
can serve selected requests before presenting the rest. There is no
requirement to keep the initial arrival order.

See `feasible_split`, `minimum_rejection` and `optimal_tail_drop` in
[Deficit.lean](../../lean/Sea/Deficit.lean).

## Connected nodes

- Uses [Exact admission against arbitrary legal transfer choices](admission.md)
- Enables [From distances to exact multi-source deliveries](geometry.md)
- Enables [One finite batch is optimal at every priority threshold](priority.md)
- Enables [Every prescribed order gets at least half the adaptive optimum](fixed-order.md)
- Enables [Measure the cost of refusing before queues settle](residual.md)
- [Research index](../../INDEX.md)
