# When delayed routing decisions lose on both rate and transmissions

**A single stale report can be harmless. Two can change what any controller can deliver.** The distinction depends on where those relays compete for forwarding opportunities. On a finite source–relay graph we can identify exactly which patterns of delay reduce maximum throughput, compute the amount lost, and give conditions under which a queue policy also spends fewer transmissions per delivery.

[Mixed-delay theorem](nodes/proofs/multi-mixed.md) · [Joint rate and price bound](nodes/proofs/multi-cross.md) · [Worked queue policy](causeways/multi.md) · [Exact price calculator](nodes/proofs/multi-complete.md) · [Proof index](INDEX.md)

## A test you can run on a graph

Suppose two sources can each reach any of three relays. If two reports are current on the timescale of interference, the controller can fill the available positions with those working relays and use the third for any remaining place. The age of the third report can grow without limit. With just **one** current report, the other two relays sometimes compete for the last place. Now delay costs throughput.

On an arbitrary bipartite graph a *circuit* is a minimal set of relays that cannot all be matched to distinct sources. Every proper subset can. The [exact test](nodes/proofs/multi-mixed.md) is whether **some circuit contains at least two relays whose scaled report ages are positive**. Exactly then, the best held throughput is strictly below what a sender observing the queues can achieve.

To maximize held throughput, visit reported-live relays from youngest to oldest report, then reported-dead relays from oldest to youngest. Keep each relay if some matching still covers the whole selection. This one order works for every possible time of the last change. A controller that knows that time cannot improve the limiting rate.

Let $M$ be the maximum matching size. Sort the ages $\alpha_i$ from youngest to oldest. The best held delivery rate is
$$
 H=sM+\sum_i w_i e^{-\alpha_i}.
$$
Here $s$ is the live probability at a redraw. The nonnegative $w_i$ measure the extra throughput from observing each successive relay given the earlier ones. They depend on the topology and ordering. Their sum is the gain from seeing all live states, and the last one is zero. With ordering fixed, another $\log 2$ mean redraw intervals of delay halve that relay's contribution. The gain from making a report current decreases as more reports become current.

## One queue policy versus two different optima

A rate advantage alone leaves a loophole. The held controller could deliver fewer packets very cheaply. Require at least $\rho$ deliveries per slot. Ask for **one** queue policy that outdelivers the fastest held policy **and** undercuts the cheapest held policy meeting that floor. The two held optima may use completely different algorithms.

For a common report age and any fixed graph with more usable relays than $M$, the [joint threshold](nodes/proofs/multi-cross.md) is **strictly below one mean redraw interval**. Beyond it both gains hold for every positive floor strictly below held capacity. Through a graph-dependent floor covering at least $s^2M$ the threshold is also necessary. For higher floors it can be a conservative bound. Longer commitments cannot raise this threshold when the redraw probability per epoch stays fixed.

![Two sources, four fair relays. At ten slots the queue price at held capacity crosses the held price at 10.44 percent of a mean redraw interval. The crossing moves earlier for longer commitments after five slots.](multi.svg)

For two sources and four fair relays at floor 1.25, the threshold is **14.14%** of a mean redraw interval with three slots per epoch, **10.44%** with ten slots and **7.47%** with eighteen slots. At a quarter of an interval a full-capacity queue policy already wins. Mixed ages also allow a joint gain even with one nearly current report.

| Complete graph, fair exits, ten slots | Delivery floor | Best held rate | Held attempts per delivery, lower bound | One queue policy, rate | Its attempts per delivery |
|---|---:|---:|---:|---:|---:|
| [2 sources, 4 relays](nodes/proofs/multi-four.md), age $1/4$ | 1.25 | 1.48675 | 3.24125 | 1.625 | $3743/1183\approx3.164$ |
| [4 sources, 8 relays](nodes/proofs/multi-mixed.md), one age zero and seven at $\log16$ | 1.5 | $2381/1024$ | $5443/1536$ | 2.5 | $286/93\approx3.075$ |

The first row rounds the held rate to five decimals and rounds the price bound down. The mixed-age price bound is sufficient for separation. The exact minimum held price at every floor remains open.

## What the queue observations buy

* **More relay choices.** For complete graphs the [exact limiting price curve](nodes/proofs/multi-uniform.md) needs only two counts in its optimization. With two sources and ten slots a fourth fair relay first helps above $839/640$ deliveries per slot and a fifth first helps above $809/512$. Some four-relay workloads require delaying decisions into a third slot once epochs reach 145 slots.
* **Information from another route.** On [two disconnected groups](causeways/multi.md), a third compulsory retry in one group changes when the other group should test a spare. A shared clock makes this possible even when fresh bits are independent. On arbitrary graphs the [benefit of a perfect redraw signal](nodes/proofs/multi-alarm.md) in attempts per delivery is at most of order $\log M/M$ at proportional floors with proportional capacity slack. Here take the rare-redraw limit on each graph first.
* **Arbitrary graphs.** A [converging sequence of finite problems](nodes/proofs/multi-limit.md) determines the whole limiting queue region even for correlated redraws with positive marginals. The [smaller linear program](nodes/proofs/multi-graph.md) is exact when the sender can return to an optimal schedule after an unobserved redraw. This works on complete graphs with independent common-probability bits. It passed [57 additional checks](nodes/oracles/multi-return.md). The general return question is open.

## Assumptions and verification

Each saturated source offers one packet per slot. First hops form a matching. Each relay holds one packet and retries every slot. A full relay rejects another first hop. Count all attempts and drain remaining relay packets at the end. The metrics use expected totals. Both controllers may idle. A queue sender can coordinate from all occupancies every slot. A held controller knows the law, receives dated reports and can use arbitrary history and randomness. It installs one matching per epoch and has no extra service feedback. Changing a matching is free at an allowed boundary.

Each epoch has $b\ge2$ slots. Independently with probability $r$ the whole interference mask is redrawn, otherwise it stays fixed. Unless stated otherwise, live bits are independent on a redraw with the same probability $0<s<1$. Report age $a_i$ is at least one epoch. Its scaled age is the limit of $ra_i$ as $r\to0$ and the expected number $Er$ of redraws in $E$ epochs diverges. A scaled age of zero still permits a positive physical delay.

These are results about a finite-buffer model inspired by backpressure routing. The queue sender can use observations beyond a deployed node's own neighborhood. A skipped offer, rejection and failed retry are different events. The theorems do not establish universal BCP dominance over CTP, quantify tail drops on hardware or charge control traffic.

From `research/routing` with Python 3.12 and Lean 4.19.0 run

```sh
python scripts/experiments/multi_mixed.py --graph 7 7 --survival 1 1/2 0 --reports 1
python scripts/experiments/multi_complete.py --sources 2 --relays 5 --slots 10 --floor 3/2
python scripts/experiments/multi_twin.py
uv run python scripts/verify.py --clean
```

The mixed-age inputs are neighborhood bit masks and survival factors $e^{-\alpha_i}$. Lean checks finite structural, arithmetic and history arguments. The probabilistic interpretation, matching reductions, optimization and limits include written proofs. See the [audit](nodes/oracles/multi-audit.md) and [verification receipt](.rising-sea/verification.json).

[Next questions](FRONTIER.md) · [Reusable lemmas](HOOKS.md) · [Research workflow](skills/rising-sea-research-engine/SKILL.md) · [Checkpoint](.rising-sea/state.json) · [One spare relay](cycle-seven.md) · [Delivery floors](cycle-six.md) · [Earlier delay results](cycle-five.md)

[Current overview](README.md)
