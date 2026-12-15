---
id: "proof-return-delay"
title: "Adding a relay can more than double the delay needed for a joint win"
state: "S7"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-return-frontier", "proof-return-rank", "proof-multi-cross", "proof-matching-held"]
enables: ["oracle-return-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/return_delay.py", "command": "python scripts/experiments/return_delay.py", "last_exit_code": 0}, {"path": "scripts/experiments/return_frontier.py", "command": "python scripts/experiments/return_frontier.py", "last_exit_code": 0}, {"path": "scripts/experiments/multi_cross.py", "command": "python scripts/experiments/multi_cross.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Adding a relay can more than double the delay needed for a joint win

At a floor of **1.8 deliveries per slot** let a controller receive reports that are **4% of a mean redraw interval** old. Hold each command for ten slots. On the three-source graph $AB,CD,AC$ a single queue policy can beat every eligible held controller on both rate and transmissions per delivery. Give the third source one new option $E$ and the simultaneous win becomes impossible at this age.

In fact the new relay raises attainable throughput for both senders. At ten slots it leaves the whole queue price curve unchanged over the old feasible range. It helps the held controller raise the rate a queue sender must beat. At eighteen slots it also makes some queue rates cheaper, and the delay needed for a joint win still increases.

## Which controllers and what delay?

Use the [joint comparison](multi-cross.md). Sources have a packet each slot, relays have one place, and all residents attempt the exit each slot. Count all transmissions, including rejected first hops, failed retries and terminal recovery. The held controller receives all exit reports with the same delay, knows the law and may exploit its entire report and command history and private randomness. It commits a partial matching for $b$ slots, attempting those sends even at full relays. It receives no other feedback. The coordinated queue sender can choose a new matching each slot based on all queue occupancies and past actions. Either may idle. Changes themselves are free.

Each epoch changes the entire mask with probability $r$ by drawing independent bits with live probability $s$. Otherwise it copies the mask. Take $r\to0$, $Er\to\infty$ in $E$ epochs at fixed graph and $b\ge2$, with report delay $a$ epochs and $ra\to\alpha$. A joint win requires positive limiting margins in both metrics. The fastest and cheapest eligible held policies can be different.

## A comparison for any graph extension at fixed rank

Let $M$ be maximum matching size, $Y$ expected live matching size, $Q$ the minimum queue price at a delivery floor, and $H(\alpha)=sM+e^{-\alpha}(Y-sM)$ the held capacity. Assume a usable spare. The earlier theorem gives a unique crossing $\alpha_J$ at which $Q(H(\alpha_J))=P_s(\alpha_J)$, where $P_s$ is a graph-independent lower bound on held price. At a positive floor below held capacity, delay strictly above this crossing suffices. Necessity holds through a certified floor for which a held policy can attain the price bound. In particular the threshold is sharp for floors through $s^2M$.

Add options without changing $M$, giving functions $Q',H'$ and $Y'>Y$. At the **old** crossing write $h=H(\alpha_J)$ and $h'=H'(\alpha_J)>h$. The new crossing is later precisely when
$$
             Q'(h')-Q'(h) > Q(h)-Q'(h).
$$
Indeed the old held price bound is unchanged and the crossing function $Q'(H'(\alpha))-P_s(\alpha)$ is strictly decreasing. The left side is the price of the extra rate now required. The right side is the saving at the old rate. Since $Q'$ increases strictly above $sM$, **if the new options do not lower the price at $h$, the crossing must move later**. No particular form of the queue frontier is required.

## An asymmetric example with certified intervals

Each row uses independent fair exits. The last column is rounded down. At any positive floor up to that number and strictly below held capacity, a strict joint win is possible exactly for ages above the crossing.

| Slots | Source neighborhoods | $Y$ | Strict lower age | Strict upper age | Guaranteed floor |
|---:|---|---:|---:|---:|---:|
| 10 | $AB,CD,AC$ | $31/16$ | 0.029535310518 | 0.029535310519 | 1.881 |
| 10 | $AB,CD,ACE$ | $71/32$ | 0.070628002699 | 0.070628002700 | 2.071 |
| 18 | $AB,CD,AC$ | $31/16$ | 0.029107247467 | 0.029107247468 | 1.882 |
| 18 | $AB,CD,ACE$ | $71/32$ | 0.052409081306 | 0.052409081307 | 2.107 |

For every integer $2\le b\le17$, the [exact price comparison](return-frontier.md) gives equality of the two queue curves on the common domain, so the crossing always moves later. At $b=18$ the price saving starts above $8719/4608$. The table verifies that the extra rate still costs more than the saving.

For a direct check of the opening example, at $\alpha=1/25$ the two held capacities are approximately $1.92035$ and $2.19057$. The held price bound is about $3.03980$. Without $E$, mix the queue policy at capacity and a fixed maximum matching with respective probabilities $34/35$ and $1/35$. This gives $y=77/40$ at price $3499/1155$, about $3.02944$. With $E$, even the minimum queue price at the held capacity is above the held price bound, and an eligible held policy can attain that bound. Feasibility of reaching the floor alone does not imply a joint win.

## Reproduce the bounds

The [calculator](../../scripts/experiments/return_delay.py) accepts one bit mask per source. It verifies a full set of rational [queue certificates](return-frontier.md) before doing the age comparison. The [rank result](return-rank.md) proves exactness on this entire class of rank-three graphs. Beyond the proved classes, successful verification of the individual certificates still suffices.

```sh
python scripts/experiments/return_delay.py --graph 3 12 5 --slots 10
python scripts/experiments/return_delay.py --graph 3 12 21 --slots 10
python scripts/experiments/return_delay.py --graph 3 6 --slots 4 --live 2/3
```

The script brackets the crossing in trillionths of a mean interval. Write $q=1-s$. The [held calculation](multi-cross.md) uses
$$
 J=\frac q2\left(e^\alpha-1+\int_0^\alpha e^{(1-2s)x}\,dx\right),\qquad
 P_s=\frac2s-\frac qs\frac{(1-J)_+}{s e^\alpha+q}.
$$
On $[0,1]$ the exponential is bounded by its rational Taylor sum through degree 25 and the same sum plus the first omitted term times $1/(1-\alpha/27)$. Take reciprocals for negative exponents. The integral is $\alpha$ when $s=1/2$ and $(e^{(1-2s)\alpha}-1)/(1-2s)$ otherwise. Use the upper held price and lower queue price at the lower endpoint, then the reverse at the upper endpoint. At upper age $u$ the floor guarantee uses the lower enclosure of
$$
 (s+q e^{-u})\max\left\{sM,\frac{Y}{1+(q/s)(1-e^{-su})}\right\}.
$$
This is the earlier reservation bound with its conservative coefficient one. The command refuses an unresolved sign instead of guessing from floating point.

## Connected nodes

- Uses [When a fifth relay first lowers the price on an asymmetric graph](return-frontier.md)
- Uses [A return theorem through rank five for fair exits](return-rank.md)
- Uses [A joint advantage before one mean redraw interval on any matching graph](multi-cross.md)
- Uses [The full cost and delivery boundary for a held matching on any bipartite graph](matching-held.md)
- Enables [Independent replay of the queue price and report-age results](../oracles/return-audit.md)
- [Research index](../../INDEX.md)
