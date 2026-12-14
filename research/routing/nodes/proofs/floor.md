---
id: "proof-pooled-floor"
title: "Five halves is sharp only with at most one delivery"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-frozen", "sea-epoch"]
enables: ["proof-efficiency", "anchor-rate", "proof-rate-frozen", "proof-fixed-rate", "proof-price-cross", "proof-rate-special"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/RatioFloor.lean", "theorems": ["Routing.RatioFloor.half", "Routing.RatioFloor.segment", "Routing.RatioFloor.failure_bound", "Routing.RatioFloor.ledger_total", "Routing.RatioFloor.pooled_floor", "Routing.RatioFloor.attained"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Five halves is sharp only with at most one delivery

For every positive horizon $H=3E$ and every copy probability $p$, the least pooled attempts per delivery among queue-only policies is **exactly $5/2$**. Every policy attaining that value delivers at most one packet on each positive-probability trajectory. Requiring more than one delivery in expectation makes the bound strict.

Use the [three-relay model](../direct/relay-hold.md). Queues start empty, A is installed, changes consume one offer and residents attempt service even during setup. The controller gets all pre-offer queue vectors and remembers its actions. It receives **no exogenous exit reports**. A choice of random seed is independent of the mask process. We compare $\mathbb E T/\mathbb E Y$ for $\mathbb E Y>0$, where $T$ counts data attempts and $Y$ counts deliveries including recovery. With $J$ relay rejections and $F$ failed exits, the packet ledger gives

$$
 T=2Y+J+F.
$$

## Why failures cost at least half an attempt per admission

Condition on the private seed and on all copy and redraw flags. Start a segment at the first traffic slot and at each subsequent redraw, even when a redraw repeats the mask. Each segment has a fresh independent mask. Each individual exit is blocked with marginal probability $1/2$. Its length $L$ is fixed by the flags. Condition also on the past at the start of the segment.

* If a relay contains a packet, choose one such relay before the draw. When its exit is blocked the resident fails in all $L$ slots. The expected number of failures is at least $L/2$, and the segment admits at most $L$ packets.
* If all queues are empty, no observation reveals anything about the mask before the first stay. Prior changes just install routes and lose offers. If there is no stay, the segment admits nothing. Otherwise the first stay and its relay are independent of this fresh mask. With $h$ slots remaining, including that stay, the new packet fails in all $h$ slots with probability $1/2$. There are at most $h$ admissions.

In either case twice the expected failures cover expected admissions. Add the inequalities over segments, then average over flags and private seeds. With recovery, total admissions equal $Y$. Hence $2\mathbb E F\ge\mathbb E Y$ and $2\mathbb E T\ge5\mathbb E Y$.

For equality, alternate routes until the last slot and then stay. This loses $H-1$ offers. The single admitted packet costs one first hop and one successful exit, with one additional failed attempt half the time.

## The price of requiring more deliveries

Let $s$ be the probability that the first stay occurs before the last slot. The preceding proof gives the stronger inequality

$$
 2\mathbb E T-5\mathbb E Y\ \ge\ 2\mathbb E F-\mathbb E Y\ \ge\ s/2.
$$

Fix flags and a seed for which the first stay is early. Until that stay every queue is empty. If at least two slots remain in the segment, its first admission leaves the installed relay full with probability $1/2$. On that event the next offer must be lost, whether the controller stays or switches. This reduces the admission bound from $h$ to $h-1/2$ in expectation.

If the first stay ends a segment, another segment follows. With probability $1/2$ the installed queue enters that segment full. Conditional on that history its first offer is certainly lost, so admissions are at most $L-1$ while expected failures are at least $L/2$. This again gives at least half a unit of slack. All other segments have nonnegative expected slack by the preceding argument.

Thus equality requires $s=0$. The only possibilities are switching throughout or staying just at the last slot. Since $\mathbb E Y\le 1+(H-1)s$, a feasible delivery floor $\mathbb E Y\ge y>1$ implies

$$
 \frac{\mathbb E T}{\mathbb E Y}
 \ge \frac52+\frac{y-1}{4(H-1)y}.
$$

This bound need not be sharp for a specified floor.

## Which controller wins?

The recency rule stays on the initially empty A, so it pays strictly more than $5/2$ for $H>1$. When recency beats every held policy on expected drops, that is a guarantee for the delivery objective. The pooled floor instead describes what **any** queue-only policy must pay per delivery, even one that sacrifices throughput. For a held policy to beat all queue-only policies on this second objective it must itself have positive expected deliveries and cost strictly below $5/2$.

## Verification

[RatioFloor.lean](../../lean/Sea/RatioFloor.lean) uses the history policy and slot replay from [Frozen.lean](../../lean/Sea/Frozen.lean). The theorem `segment` proves the conditional bound for any incoming state, history and segment length by induction through the uninformative setup slots. For any fixed list of segment lengths, `failure_bound` composes the independent draws while carrying both queues and observed histories forward. Each segment contributes a factor of 32 to the total weight. The ledger gives `pooled_floor`, and `attained` checks a policy that knows only the total horizon and observed history for every list ending in a positive length. The arguments averaging over flags and private seeds and giving the strict delivery-floor refinement are supplied here in prose.

## Connected nodes

- Uses [How many offers make a frozen report useful?](frozen.md)
- Uses [What one held relay command costs](../sea/epoch.md)
- Enables [More deliveries with fewer attempts per delivery](efficiency.md)
- Enables [When can a private coin save attempts?](../../anchors/rate.md)
- Enables [Exact attempt costs at every frozen delivery floor](rate-frozen.md)
- Enables [A higher delivery floor can reverse the winner at fixed persistence](fixed-rate.md)
- Enables [A single price crossing below a critical delivery fraction](price-cross.md)
- Enables [From packet transitions to two optimal private coins](rate-special.md)
- [Research index](../../INDEX.md)
