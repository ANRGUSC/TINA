---
id: "direct-plan"
title: "Plan a burst on your own graph"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-geometry", "refuted-word"]
enables: ["direct-flow"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/plan.py", "command": "python scripts/plan.py", "last_exit_code": 0}, {"path": "scripts/plan.py", "command": "python scripts/plan.py --reverse", "last_exit_code": 0}]}
extension_hooks: []
---

# Plan a burst on your own graph

The [planner](../../scripts/plan.py) implements the subset test. Run from `research/routing`.

Run `python3 scripts/plan.py` for four JSON examples, or `python3 scripts/plan.py graph.json` for one graph. Use `-` for standard input. Add `--reverse` to reverse the order in which legal moves are considered. The planner uses only the Python standard library.

For example, save this as `graph.json`.

```json
{
  "capacities": [10, 2],
  "edges": [[0, 1, 1]],
  "exits": [[1, 1]],
  "demand": [9, 0]
}
```

Vertices are numbered from zero. Give one nonnegative integer capacity and demand per vertex. Each edge `[u,v,h]` transfers one packet if $q_u>q_v+h$ and $v$ has room. Its integer penalty must be positive. An exit `[v,h]` delivers one packet if $q_v>h$ during recovery. Exit penalties may be zero. Both lists may be empty. At most 12 vertices may have positive demand because the planner enumerates their subsets. Invalid input returns a JSON error and status 2.

The planner starts at the greatest stable occupancy with exits open. It closes exits, chooses a maximum feasible batch, and recomputes the next source after every complete relaxation. When several batches fit, lower-numbered sources get priority in selecting the batch. The planner checks a refusal at every source with excess demand, counts identical repeats together, then opens the exits and verifies return to the initial occupancy.

- `bounds.witness` gives a source subset whose demand exceeds its reachable space by the minimum unavoidable loss. The empty subset certifies zero loss. `singleton_ranks` follows `active_sources` order.
- `admission_order` records the first 256 accepted offers. `order_omitted` counts the rest. The planner simulates every accepted packet, so large feasible bursts take longer.
- `delivered` counts exits over the whole cycle. Queue counts alone cannot identify which packets departed. `movements.total` counts internal hops and exits. Service is reliable and rejected offers cost no transmissions.

The example delivers nine packets. Changing the second capacity to one leaves that receiver full at rest, preventing upstream movement and reducing deliveries to zero. In the triangle demo both move orders deliver six with different admission orders. In the overload demo the six offers match total reachable space, but source 0 demands four and can reach only three. Exactly one refusal is necessary.

## Connected nodes

- Uses [From distances to exact multi-source deliveries](../proofs/geometry.md)
- Uses [A fixed source order need not realize a feasible demand](../friction/fixed.md)
- Enables [Compute the optimum without enumerating source subsets](flow.md)
- [Research index](../../INDEX.md)
