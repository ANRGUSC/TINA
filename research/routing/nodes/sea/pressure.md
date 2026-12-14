---
id: "sea-pressure"
title: "Legal transfers and equilibrium bounds"
state: "S2"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["anchor-graphs"]
enables: ["oracle-graphs", "proof-saturation", "proof-ledger"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/OrderBounds.lean", "theorems": ["Pressure.stable_iff", "Pressure.Stable.joined", "Pressure.Stable.met", "Pressure.Step.upper", "Pressure.Step.lower", "Pressure.Run.upper", "Pressure.Run.lower"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Energy.lean", "theorems": ["Pressure.step_energy", "Pressure.walk_energy", "Pressure.settle_exists", "Pressure.run_mass", "Pressure.closed_count"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Legal transfers and equilibrium bounds

A network has any finite vertex type with a complete enumeration, any
capacities $C_v\ge0$, directed edges with strictly positive integer
penalty $h$, and optional sink exits of nonnegative integer penalty.
A transfer from $u$ to $v$ moves one packet when

$$q_u > q_v+h \quad\text{and}\quad q_v<C_v.$$

A live exit at $u$ removes one packet when $q_u$ exceeds its penalty.
All moves are serial, observe current queues and succeed. Rejected
offers remain outside the network. No packet disappears in transit.
The receiver guard is essential for heterogeneous capacities. Equal
capacities already imply it. This is a model of realized successful
service, with no assumption that each decision consumes a fixed time.

The state space is a product of finite chains. `Pressure.stable_iff` in
[OrderBounds.lean](../../lean/Sea/OrderBounds.lean) says an internally
stable state has $q_u\le q_v+h$ on each edge with room at the receiver.
Stable states are closed under pointwise min and max. With exits open,
also enforce $q_u\le t_u$ at each enabled exit. A transfer could cross
a stable upper bound only at its receiving coordinate, and a lower
bound only at its sender. In either case the same transfer would have
been legal at the bound, a contradiction. See `Step.upper` and
`Step.lower`. Composition preserves these inequalities.

[Energy.lean](../../lean/Sea/Energy.lean), `step_energy` and
`walk_energy`, proves termination. An internal transfer reduces the
sum of squared occupancies by $2(q_u-q_v-1)\ge2$. An exit decreases
it by at least one. Thus each relaxation has a finite endpoint, even
on directed cycles, with no fairness assumption beyond continuing when
a legal move is available. Zero-penalty bidirectional transfers can
oscillate. An arbitrary unstable start need not have a unique endpoint.

## Connected nodes

- Uses [Five finite queue graphs](../../anchors/graphs.md)
- Enables [Independent enumeration of directed graphs and outage sets](../oracles/graph-checks.md)
- Enables [Exact storage before the first loss on a directed graph](../proofs/saturation.md)
- Enables [Account for every attempt on arbitrary directed walks](../proofs/ledger.md)
- [Research index](../../INDEX.md)
