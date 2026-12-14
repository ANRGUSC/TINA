---
id: "causeway-rate"
title: "The price of a delivery guarantee"
state: "S8"
track: "causeway"
status: "verified"
branch_budget_remaining: null
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-rate-special", "proof-rate-frontier", "oracle-rate", "proof-price-cross", "proof-sharp-fixed", "proof-fixed-rate", "hybrid-idle", "proof-matching-queue", "proof-matching-held", "proof-aged-graph", "sea-rate-general", "proof-slow-short", "proof-joint-graph"]
enables: ["oracle-rate-audit"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/Rate.lean", "theorems": ["Routing.Rate.represent", "Routing.Rate.all_queues", "Routing.Rate.deterministic", "Routing.Rate.support3", "Routing.Rate.all_mixtures", "Routing.Rate.queue_infeasible", "Routing.Rate.queue_values", "Routing.Rate.queue_attained", "Routing.Rate.one_command", "Routing.Rate.held_three", "Routing.Rate.on_dead", "Routing.Rate.held_values", "Routing.Rate.held_optimum", "Routing.Rate.frozen_probe", "Routing.Rate.redraw_probe", "Routing.Rate.two_epoch_points", "Routing.Rate.before_bound", "Routing.Rate.before_value", "Routing.Rate.queue_six", "Routing.Rate.frozen_lower", "Routing.Rate.frozen_attained", "Routing.Rate.left_endpoints", "Routing.Rate.redraw_coins"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/RateDual.lean", "theorems": ["Routing.RateDual.mix", "Routing.RateDual.mix_tight", "Routing.RateDual.infeasible", "Routing.RateDual.lower", "Routing.RateDual.pooled", "Routing.RateDual.equality", "Routing.RateDual.optimal", "Routing.RateDual.coin_mass", "Routing.RateDual.coin_floor", "Routing.RateDual.two_point"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/rate_plot.py", "command": "python scripts/experiments/rate_plot.py", "last_exit_code": 0}, {"path": "scripts/experiments/rate_frontier.py", "command": "python scripts/experiments/rate_frontier.py", "last_exit_code": 0}, {"path": "scripts/experiments/rate_oracle.py", "command": "python scripts/experiments/rate_oracle.py", "last_exit_code": 0}, {"path": "scripts/experiments/price_cross.py", "command": "python scripts/experiments/price_cross.py", "last_exit_code": 0}, {"path": "scripts/experiments/queue_rate.py", "command": "python scripts/experiments/queue_rate.py", "last_exit_code": 0}, {"path": "scripts/experiments/matching_queue.py", "command": "python scripts/experiments/matching_queue.py", "last_exit_code": 0}, {"path": "scripts/experiments/matching_held.py", "command": "python scripts/experiments/matching_held.py", "last_exit_code": 0}, {"path": "scripts/experiments/aged_graph.py", "command": "python scripts/experiments/aged_graph.py", "last_exit_code": 0}]}
extension_hooks: []
---

# The price of a delivery guarantee

**Six offers suffice for the cheaper sender to change when the
delivery target changes.** A short proof gives the optimal coin. The
same supporting-line calculation selects policies for larger networks.

## Which transmissions count?

A source has one offer each slot. There are three unit relay buffers,
initially empty, and A is installed. A change of relay loses the offer.
Staying sends one first hop, which is rejected if the relay is full.
Every occupied relay then tries to exit, even during setup. A failed
packet stays and retries each slot. Drain each final resident in one
more attempt. If $Y$ counts deliveries, $F$ failed exits and $J$
rejected first hops, then
$$
 T=2Y+F+J .
$$
Every admitted packet has two successful transmissions. Lost offers,
including changes of route, reduce the delivery count.

An epoch has three slots. Each exit works for a whole epoch or
fails throughout. A mask is the set of working exits. A fresh mask has weight one on empty and full,
five on each of the six other subsets, total 32. Copy the last set
with probability $p$, otherwise draw independently. Start in the
stationary law. A **held** policy sees exit reports aged one, two and
three epochs for A, B and C and chooses one route per epoch. At
startup it knows ABC at date $-3$, AB at $-2$ and A at $-1$.
One new dated observation per exit arrives at each later epoch.
No queues or service outcomes are reported to it. A
**queue** policy sees the occupancy vector before every slot and
remembers its own commands. Both may optimize against the known law
using their entire available history. Neither gets a free idle here.

For $E$ epochs minimize $t/y=\mathbb E T/\mathbb E Y$ subject to
$y\ge g=3E\rho>0$. This is a pooled ratio with a mean delivery
requirement. It does not promise a fraction on every run.

## Verify an optimal coin from the packet laws

First take one epoch and $\rho=3/4$, so $g=9/4$. Two queue programs
give the following pairs.

| Action after startup | $y$ | $t$ |
|---|---:|---:|
| Change twice, then stay | $1$ | $5/2$ |
| Stay on A, stay forever on success, otherwise switch to B and stay | $5/2$ | $107/16$ |

The first program admits just the last offer. Its exit fails with
probability one half. The second delivers three at cost six if A
works. If A fails it delivers two and pays seven plus one if B fails.
A fails with probability $1/2$ and both fail with probability $6/32$.

For any deterministic queue tree, $67y\le24t+7$. To check the
universal quantifier, the first action is fixed. The only new
observation after slot one is whether a first stay failed. If it
stayed, the second slot either tests that same bit or changes route.
If it changed, the second slot reveals at most one bit. Each
deterministic tree therefore reduces to one first, two possible
second and two possible third actions. Enumerate these $3^5$ tables
on the eight masks and weight by the stated law. The
[Lean instantiation](../lean/Causeway/Rate.lean) checks this
reduction, the inequality and the deterministic optimum from the
packet transitions.

Averaging preserves the inequality for any private seed. Hence
$t/y\ge67/24-7/(24g)=575/216$. Take the second policy with
probability $5/6$ before the run. This hits the floor and the bound
exactly. The best feasible deterministic policy costs $107/40$.
[The same formal calculation](../nodes/proofs/rate-special.md)
also checks the six-offer frozen queue optimum ($p=1$) $1115/411$ at $3/4$.

## Change the floor, holding the network fixed

For two epochs with $p=1/2$, run the [optimizer](../scripts/experiments/rate_frontier.py) from the research
directory.

```sh
python3 scripts/experiments/rate_frontier.py --epochs 2 --copy 1/2 --floor 1/2
python3 scripts/experiments/rate_frontier.py --epochs 2 --copy 1/2 --floor 2/3
```

| Required mean | Minimum queue price | Minimum held price | Cheaper |
|---|---:|---:|---|
| 3 | $335117/123600$ | $1506145/550902$ | Queue |
| 4 | $454301/164800$ | $1506145/550902$ | Held |

The queue line $t\ge(7449/2575)y-4487/8240$ is tight at
$(5/2,107/16)$ and $(5135/1024,14297/1024)$.
Mix in the high program with probability $512/2575$ or $1536/2575$.
The held optimum already delivers more than four. The
[finite solver](../nodes/proofs/rate-frontier.md) returns both
programs and their price. An [independent tree](../nodes/oracles/rate.md)
checks all exposed edges. These changing-mask optima use exact
rational computation. Lean checks the general
[supporting inequality](../lean/Sea/RateDual.lean) and selected
packet replays.

## How far does this extend?

![Price boundary and the value of fast reports](../rate.svg)

* **Original three relays.** Put $r=1-p$. Take $E\to\infty$, $r\to0$ and $Er\to c$.
  For a fixed fraction $0<\rho<31/32$ the limiting
  [price comparison](../nodes/proofs/price-cross.md) changes direction
  once as $c=Er$ grows if $\rho<3107936/5651407$, and never at finite
  $c$ otherwise. At $1/2$ the change is at $c\approx64.996$.
  [Explicit finite bounds](../nodes/proofs/sharp-fixed.md) and
  [fixed probabilities](../nodes/proofs/fixed-rate.md) give separate
  checks. The [idle experiment](../nodes/hybrid/idle.md) shows how
  much the command menu matters.
* **A different experiment with competition.** Give both classes
  an idle option. On any fixed finite bipartite source–relay graph with at least one edge and independent
  fair exits on redraws, let $r\to0$ and $Er\to\infty$. A fixed
  maximum matching of size $m$ lets the queue controller test each
  of its relays every slot. Send to empty matched buffers and let
  the residents in full buffers retry. Its limiting rate is $m/2$ at three
  attempts per delivery. [Every queue controller](../nodes/proofs/matching-queue.md)
  pays more above that rate. [Held matchings](../nodes/proofs/matching-held.md)
  paying three can reach the expected maximum matching into the
  live set if all report ages times $r$ vanish. Write $M$ for that expected size. At common
  age $a$ with $ar\to\alpha$, the [maximum held throughput](../nodes/proofs/aged-graph.md)
  without a price cap becomes $m/2+e^{-\alpha}(M-m/2)$.
  A positive scaled age raises the price above three. The right plot uses two sources that can each reach all
  three relays.

At a target of $5/4$ packets per slot in the second experiment, set
$ar\to\log(4/3)$. One queue policy delivers $11/8$ at price at
most $34/11$. Every eligible held policy delivers at most $41/32$
at price at least $22/7$. The [general separation and a finite
instance](../nodes/proofs/joint-graph.md) give the strict comparisons.
[Spare.lean](../lean/Causeway/Spare.lean) checks the finite
implications from explicit bounds on the packet counts.

These limits are analytic proofs with Lean checks of finite steps
and exact numerical tests. The models separate information, timing,
queueing and setup. Neither is an implementation of a deployed
routing protocol.

## Connected nodes

- Uses [From packet transitions to two optimal private coins](../nodes/proofs/rate-special.md)
- Uses [An exact finite optimizer for a required delivery rate](../nodes/proofs/rate-frontier.md)
- Uses [Raising the delivery floor can reverse the cost ranking](../nodes/oracles/rate.md)
- Uses [A single price crossing below a critical delivery fraction](../nodes/proofs/price-cross.md)
- Uses [One unresolved lane gives the sharp queue price above half rate](../nodes/proofs/sharp-fixed.md)
- Uses [A higher delivery floor can reverse the winner at fixed persistence](../nodes/proofs/fixed-rate.md)
- Uses [A free idle in place creates two more optimal search policies](../nodes/hybrid/idle.md)
- Uses [Exactly which source rates cost three attempts on a graph?](../nodes/proofs/matching-queue.md)
- Uses [The full cost and delivery boundary for a held matching on any bipartite graph](../nodes/proofs/matching-held.md)
- Uses [A graph scaling law for stale reports](../nodes/proofs/aged-graph.md)
- Uses [A limiting delivery and transmission region on finite networks](../nodes/sea/rate-general.md)
- Uses [Why a third report of age two already moves the crossing](../nodes/proofs/slow-short.md)
- Uses [One spare relay gives simultaneous improvements at large report ages](../nodes/proofs/joint-graph.md)
- Enables [Replaying the delivery-floor and graph results](../nodes/oracles/rate-audit.md)
- [Research index](../INDEX.md)
