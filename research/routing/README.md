# How much routing information is a packet worth?

**A fifth relay can more than double the report delay needed for a queue policy to win on both delivery and transmission cost.** The extra relay raises capacity. For ten-slot commitments it does nothing to lower the minimum queue price at any delivery rate the original network could sustain. The held controller can now deliver more, making it harder to beat.

[Delay theorem](nodes/proofs/return-delay.md) · [Exact price theorem](nodes/proofs/return-rank.md) · [Price calculator](nodes/proofs/return-frontier.md) · [Worked counterexample](causeways/return.md) · [Mixed report ages](cycle-eight.md) · [Proof index](INDEX.md)

## Add one forwarding option

Three sources can reach $AB$, $CD$ and $AC$ respectively. Give the third source a new relay $E$. On a fresh draw each exit independently works with probability one half. The held controller knows the law and the entire delayed report history. It installs one matching for an epoch. The queue sender can rematch every slot using current occupancies.

At **1.8 required deliveries per slot**, ask for one queue policy that outdelivers the fastest held controller and spends fewer transmissions per delivery than the cheapest eligible one. The two held optima may use different policies.

![Report-age crossings at a delivery floor of 1.8. At ten slots adding E moves the crossing from 2.95% to 7.06%. At eighteen slots it moves from 2.91% to 5.24%.](return.svg)

At an age of 4% and ten slots, without $E$ a queue policy delivers **1.925** at **3.02944** attempts per delivery. The fastest held policy delivers about 1.92035. Any eligible held policy costs at least 3.03979. With $E$ the fastest held policy delivers about 2.19057. Reaching even that rate by queue feedback already costs more than an eligible held policy pays. The [exact brackets and construction](nodes/proofs/return-delay.md) give the proof, the range of delivery floors and a comparison rule for any extension preserving matching rank.

At eighteen slots $E$ starts [saving transmissions](nodes/proofs/return-frontier.md) above $8719/4608$ deliveries per slot. The delay crossing still moves later. The first graph has capacity $31/16$ and the second $71/32$.

## From unbounded histories to a finite price calculation

A sender can remember an arbitrarily long sequence of queue observations. A smaller optimization records which exits have worked or failed since the **last actual redraw**. It follows the copy schedule through the first disagreement, including every test in that slot. If every observation agrees, a real sender cannot tell which old observations are still current. So the [finite optimization](nodes/proofs/multi-graph.md) initially gives a bound. The question is when it computes the true minimum transmissions per delivery at **every** feasible positive floor.

Let $d$ be the number of usable relays and $M$ the most that can receive simultaneously. Each of the following is sufficient, with no restriction on topology beyond the stated matching model. For common independent live probability $s$, write $q=1-s$.

| Where the finite calculation is exact | What the proof uses |
|---|---|
| [$M\le3$ at any $s$, or $s\ge1/2$ and $q(M-3)\le1$](nodes/proofs/return-rank.md) | One fewer retry can cover the cost of testing several relays in stages. Every optimal schedule can continue after silence. |
| [$(q/s)(d-M)\le1$ at any rank](nodes/proofs/return-spares.md) | Above break-even an optimal initial search tests at least $M$ labels in expectation. Even completing the entire mask has a bounded additional cost. |
| [Unequal independent probabilities](nodes/proofs/return-unequal.md) | For every feasible set and each member $a$, require $s_a$ times the sum of the other members' failure odds to be at most one. |
| [Complete graphs at common $s$](nodes/proofs/multi-uniform.md) | Two counts suffice, regardless of rank or number of spares. |

At fair exits this covers **every graph with at most seven relays** and every graph with at most five simultaneous sends, however many relays it has. At 90% reliability those figures become **23 relays** or **13 simultaneous sends**. For **two-slot epochs** the [earlier sends argument](nodes/proofs/return-rank.md#earlier-sends-when-the-slope-is-high) extends the fair guarantee to 13 relays or 11 simultaneous sends, and the 90% guarantee to 42 relays or 32 simultaneous sends. These are sufficient ranges. Exactness for all independent, equally reliable exits remains open. At larger sizes the calculator can still prove an instance by checking the return after silence.

## What perfect change notifications can buy

Consider a third sender. It sees the queues and learns **after the opening slot** whether interference was redrawn. It never learns an untested bit directly. At floor $\rho$ let $P_Q$ and $P_N$ denote minimum attempts per delivery with queues alone and with these notifications. For independent fresh bits of possibly unequal probabilities, $s_*$ is the least live probability. The [information bound](nodes/proofs/return-flag.md) gives
$$
 0\le P_Q(\rho)-P_N(\rho)\le\frac{1}{s_*\rho}.
$$
This bound works for any family of feasible send sets closed under deletion. It needs no reserve of unused capacity. At 75% of rank, when feasible, fair exits give an upper bound of 0.02667 attempts per delivery for rank 100 and 0.00267 for rank 1,000. Take the limiting price on each graph before increasing rank.

**At maximum delivery the two prices agree exactly on every matching graph.** This common price is independent of the number of slots per epoch. At smaller rates a notification can help. For a fixed reward above break-even, the difference in maximum reward minus failures even decays exponentially with rank at common fixed $s$. This last statement concerns the score, with no uniform exponential claim for all prices.

## Where the calculation breaks

In a [three-relay example](causeways/return.md), observing a second working exit changes the conditional probability that a third works from $1/2$ to $1/10$. A redraw can erase the evidence without changing any visible queue. The local decision is already ambiguous at two slots. At ten slots it first creates a [strict long-run gap](nodes/proofs/return-gap.md) at the tested reward. At a floor of $7809/5120$ the finite program predicts $6611/2603$ attempts per delivery. Every queue policy costs at least $348/137$, a difference of at least $1/2603$. The earlier [convergent optimization](nodes/proofs/multi-limit.md) remains available for correlated draws.

## What the model measures

Each saturated source has an offer per slot. First hops form a matching. Each relay holds one packet. All residents, including new admissions, try their exits every slot and retry failures automatically. Both controllers may idle. Held commands repeat even at full relays. Count rejections, failures and successful hops, including terminal recovery. Price is total expected attempts divided by total expected deliveries. Costs of signaling and switching are omitted.

There are $E$ epochs of $b\ge2$ slots. At each boundary the exit mask is independently redrawn with probability $r$ and otherwise persists. The results take $r\to0$ and $Er\to\infty$ at fixed graph and $b$. An age of 4% means a report delay of $a$ epochs with $ra\to0.04$. [Mixed delays](nodes/proofs/multi-mixed.md) have a separate graph criterion.

The queue sender coordinates from all occupancies. This model isolates a mechanism behind the original backpressure observations. It does not identify that sender with deployed BCP, establish universal dominance over CTP, or measure hardware tail drops.

## Reproduce the results

From `research/routing`, encode each source by the sum of its neighbors' bits, with $A,B,C,D,E$ worth $1,2,4,8,16$.

```sh
python scripts/experiments/return_delay.py --graph 3 12 21 --slots 10
python scripts/experiments/return_frontier.py --graph 3 12 21 --slots 18 --floor 31/16 > policy.json
python scripts/experiments/return_frontier.py --verify policy.json
python scripts/experiments/return_gap.py
uv run python scripts/verify.py --clean
```

The full certificate includes the policy, stationary frequencies and all supporting bounds. The state count can grow as $3^d$. The [audit](nodes/oracles/return-audit.md) distinguishes the Lean results, exact numerical certificates and written arguments. Lean checks the core comparison given paired schedules. The stronger rank construction and the limiting stochastic arguments are written proofs.

[Verification receipt](.rising-sea/verification.json) · [Standing targets](TARGETS.md) · [Next questions](FRONTIER.md) · [Reusable lemmas](HOOKS.md) · [Research workflow](skills/rising-sea-research-engine/SKILL.md) · [Checkpoint](.rising-sea/state.json) · [Previous cycle](cycle-eight.md)
