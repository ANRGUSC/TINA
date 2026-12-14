---
id: "proof-order"
title: "The flip threshold survives every finite buffer size"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-flips", "oracle-search"]
enables: ["sea-information", "causeway-routing", "hybrid-network"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Order.lean", "theorems": ["Routing.Markov.excess_order", "Routing.Markov.capacity_crossover", "Routing.Markov.capacity_pooled_order", "Routing.Markov.capacity_no_drops", "Routing.Markov.two_slot_drops_eq", "Routing.Markov.one_slot_eq"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# The flip threshold survives every finite buffer size

Keep the symmetric two-link process and always-attempt policies from the
capacity-two calculation. [Order.lean](../../lean/Sea/Order.lean) removes
that capacity restriction. For every rational flip probability $q$ and
every $L\ge3$, $1\le K<L$, the ACK switcher has lower expected drops
and lower pooled attempts per delivery **iff** $q<1/2$. Both metrics tie
at equality and reverse for $q>1/2$. This is
`Routing.Markov.capacity_crossover`, using physical $K$.

### Argument

Let $C$ be weighted overflow after a specified number of earlier misses.
While the last attempt is a hit the two recurrences use the same transition
weights. After a miss they exchange the weights on a hit and a miss.
For the ACK rule, changing a present hit into a miss adds one to the
accumulated misses and leaves the later mismatch distribution unchanged.
Therefore its continuation cost is monotone under this change.
Induct on remaining length, exchanging the larger weight onto the larger
continuation value. This gives weak ordering in either direction.
Strictness when $K<L$ comes from a positive-weight branch with enough
misses to exceed the buffer. The fixed rule can repeatedly miss when stays
dominate. The switcher can repeatedly miss when flips dominate. These
witnesses include the endpoints $q=0$ and $q=1$ respectively.

The cost ordering only needs weak drop ordering because failures differ
strictly off $1/2$. It holds even if $K\ge L$ for $L\ge2$. Drops vanish
if the buffer fits all offers and tie for a two-slot horizon. A single
slot makes all observables identical. No inference about a general optimal
policy follows from a comparison of these two controllers.

## Connected nodes

- Uses [A causal switch can chase yesterday’s good link](flips.md)
- Uses [Independent search over schedules and information sets](../oracles/search.md)
- Enables [Two limits on information advantages](../sea/information.md)
- Enables [When does backpressure win on both metrics?](../../causeways/routing.md)
- Enables [A paired diamond simulation with feedback on both sides](../hybrid/network.md)
- [Research index](../../INDEX.md)
