---
id: "proof-capacity-jump"
title: "One receiver slot can unlock arbitrarily many deliveries"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-distance"]
enables: ["oracle-distance", "causeway-graphs"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Avalanche.lean", "theorems": ["Pressure.Avalanche.service_gain", "Pressure.Avalanche.cold_pair", "Pressure.Avalanche.warm_one", "Pressure.Avalanche.warm_two", "Pressure.Avalanche.unbounded", "Pressure.Avalanche.distance_counterexample"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# One receiver slot can unlock arbitrarily many deliveries

Take an edge from a source of capacity $N\ge3$ to a receiver of capacity
$k$. Both the edge penalty and the receiver exit threshold are one.
The peak is $(N,k)$ in the two cases below.

| Receiver slots | Recovery base | Released packets |
|---:|---|---:|
| 1 | $(N,1)$ | 0 |
| 2 | $(2,1)$ | $N-1$ |

The single-slot receiver can never exceed the exit threshold. With two
slots it alternates between admitting a packet and sending one, until
the source reaches two. The extra space unlocks upstream storage.
This works even comparing equal bursts of $N+2$ from empty. After priming,
the warm service limits have the same gap.

[Avalanche.lean](../../lean/Sea/Avalanche.lean) proves `service_gain`,
`cold_pair` and `unbounded`. With $N=10$ the substitution of local
capacities for $C$ in the uniform distance formula predicts eight in
both cases. Zero and nine put the prediction on opposite sides of the
truth. See `distance_counterexample` for the two inequalities.

## Connected nodes

- Uses [Exactly how much burst traffic can a graph absorb?](distance.md)
- Enables [Independent distance and capacity checks](../oracles/geometry.md)
- Enables [How much traffic fits during an outage?](../../causeways/graphs.md)
- [Research index](../../INDEX.md)
