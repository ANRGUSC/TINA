---
id: "proof-admission"
title: "Exact admission against arbitrary legal transfer choices"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-rank"]
enables: ["oracle-multi", "proof-deficit", "proof-bipartite", "direct-flow"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Admission.lean", "theorems": ["Pressure.admission_iff", "Pressure.robust_iff", "Pressure.safe_next", "Pressure.enough"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Tight.lean", "theorems": ["Pressure.Feasible.tight_pair", "Pressure.tight_selector"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Greedy.lean", "theorems": ["Pressure.greedy_optimal", "Pressure.greedy_value", "Pressure.Input.priority_bound"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Exact admission against arbitrary legal transfer choices

Let $d_i$ requests be available at source $i$. Write $d(S)=\sum_{i\in S}d_i$.
The following conditions are equivalent.

1. For every group of sources $S$, $d(S)\le r_x(S)$.
2. There exists a permutation of the requests which some legal history
   accepts in full. Transfers and offers may freely interleave.
3. A controller can choose one remaining request using the current
   stable queues, offer it, let an adversary run **any** legal transfers
   to rest, then repeat until all requests have been accepted.

An offer is admitted if the corresponding queue has a free slot.
The controller knows the remaining multiset, observes stable occupancies
and can reorder sources. The last qualification is essential.

### Proof idea

Start at a stable occupancy $x$ on a finite directed graph. Each accepted offer adds one unit within capacity. Serial transfers need space and $q_u>q_v+h$ with positive integer $h$. There are no exits. Let $E_i$ be the least stable profile full at $i$. Write $y_S=x\vee\bigvee_{i\in S}E_i$, where joins are componentwise maxima. The rank is $r_x(S)=|y_S|-|x|$, with bars denoting total mass.

- **Upper bound.** Track $\sum_v\min(q_v,y_S(v))$. Every accepted offer in $S$ increases this by one. A transfer decreasing it would have $q_u\le y_S(u)$ and $q_v\ge y_S(v)$, contradicting stability of $y_S$ since the receiver has space. Thus every interleaving admits at most $r_x(S)$ offers in $S$.
- **Priorities.** Saturating one source $i$ from stable $q$ ends at $q\vee E_i$. Saturating in descending unit value order therefore attains every prefix rank. Multiplying each prefix bound by the nonnegative difference between successive values, with zero appended, proves optimality for unlimited demand.
- **One offer.** At stable $q$ define $A_i=\{(v,k):q_v<k\le E_i(v)\}$ and $A(S)=\bigcup_{i\in S}A_i$. Then $r_q(S)=|A(S)|$. A positive feasible demand $d_i$ implies room at $i$. Offering there and relaxing gives a state between $q$ and $q\vee E_i$ by stability of both bounds. Total mass rises by one, so exactly one new cell in $A_i$ becomes occupied.
- **Choose the next source.** Call $T$ tight if $d(T)=|A(T)|$. Choose a positive-demand source in an inclusion-minimal tight set of positive demand, or any positive-demand source if none exists. For any tight $U$ excluding that source, tightness of $T,U$ and feasibility force $T\cap U$ tight and $A(T)\cap A(U)=A(T\cap U)$ by inclusion-exclusion. Minimality gives $d(T\cap U)=0$. Hence the new cell cannot shrink a tight bound excluding the chosen source. A zero-demand tight set has no cells. All other bounds have integer slack or their demand also drops. Repeat until all demand is served.


[Tight.lean](../../lean/Sea/Tight.lean) isolates the set argument.
`safe_next`, `admission_iff` and `robust_iff` in
[Admission.lean](../../lean/Sea/Admission.lean) connect it to serial packet
moves. Stable occupancy after one acceptance differs by one unit at
one vertex. Individual packet identities may have moved through many
queues. [Greedy.lean](../../lean/Sea/Greedy.lean) proves the unlimited
supply priority statement separately.

## Connected nodes

- Uses [Usable storage is a coverage function of the sources](rank.md)
- Enables [Independent enumeration of multi-source admissions](../oracles/multi.md)
- Enables [The most overloaded source group certifies minimum loss](deficit.md)
- Enables [Every finite bipartite neighborhood constraint occurs at capacity two](hall.md)
- Enables [Compute the optimum without enumerating source subsets](../direct/flow.md)
- [Research index](../../INDEX.md)
