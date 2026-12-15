---
id: "proof-joint-graph"
title: "One spare relay gives simultaneous improvements at large report ages"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-matching-queue", "proof-matching-held", "proof-aged-graph", "proof-queue-rate"]
enables: ["causeway-rate", "oracle-rate-audit", "anchor-spare", "proof-spare-joint"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/Spare.lean", "theorems": ["Routing.Spare.retention", "Routing.Spare.blocks", "Routing.Spare.feasible", "Routing.Spare.both"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/aged_graph.py", "command": "python scripts/experiments/aged_graph.py", "last_exit_code": 0}, {"path": "scripts/experiments/matching_queue.py", "command": "python scripts/experiments/matching_queue.py", "last_exit_code": 0}]}
extension_hooks: []
---

# One spare relay gives simultaneous improvements at large report ages

**On every finite bipartite source–relay graph with a usable spare
relay, sufficiently stale global reports allow one queue policy to
deliver strictly more while spending strictly fewer attempts per
delivery than every held policy meeting a common positive floor.**
This requires the clock, live-set and policy assumptions below.
The gap persists as the horizon grows. The policy does not need
to know the controller's algorithm or the exact age.

Use the [held matching model](matching-held.md), including the
option of an idle source for both controllers. Let $m\ge1$ be the
maximum matching size, and let the stationary live set $X$ have a
common marginal $0<s<1$. Assume every singleton live set has
positive probability. Other correlations are unrestricted.
A usable spare means **more than $m$ nonisolated relays**. Fix
$b\ge2$ slots per epoch, let $r\to0$ and $Er\to\infty$, and
let the youngest report age satisfy $ar\to\alpha$. There is no
undelayed service feedback at the held controller. The queue sender
coordinates a matching every slot from pre-offer queues and its own
actions. One setup slot on each change or resumption is allowed.
A rate is total expected deliveries per slot across all sources.
Cost is pooled data attempts per delivery, including final recovery.

## Sufficient thresholds and policy

Take the $m$ relays covered by any maximum matching and add one
more usable relay. Call this set $D$. With $M(S)$ the maximum
matching size into $S$, put
$$
 U=\mathbb E M(X),\quad V=\mathbb E M(X\cap D),\quad
 P=2+\frac{(1-s)(m+1)}V,\quad z=e^{-\alpha}.
$$
Then $sm<V\le U$. The fixed matching already covers $sm$ live
relays on average, and a singleton success at the extra relay
improves it strictly. It suffices that
$$
 sm+z(U-sm)< V,\qquad
 1/s+1/(s+(1-s)z)>P . \tag{1}
$$
These conditions hold for **all sufficiently large finite**
$\alpha$ and at infinity. Indeed $s(m+1)\le 2sm<2V$, so
$P<2/s$, the second left side at $z=0$.

Restrict the queue policy to $D$. Every $\lceil r^{-1/2}\rceil$
epochs, test each label once, with setup as required. An occupied
relay tests itself. For an empty relay select any neighbor and send.
Retain the observed live set and use a maximum matching into it
until the next test block. Skip transmissions into full buffers
throughout. If a chosen exit fails, use any fixed fallback that avoids
full buffers until the next block. Under a constant mask
this policy achieves the desired matching after a bounded number
of slots. Blocks containing a redraw cost an expected $O(\sqrt r)$
fraction of the slots. The argument uses only constant masks within
each uninterrupted stretch and works for spatially correlated bits.
It gives rate $V+o(1)$. There are no rejections and failures at a
relay can occur only when that exit is blocked. Thus there are at
most $(1-s)(m+1)$ expected failed attempts per slot, proving the
upper cost bound $P+o(1)$. As a variant one may use any diverging
block length $L$ with $rL\to0$.

Grant every report the youngest age. This can only improve the
held optimum since earlier reports are retained. The
[delay law](aged-graph.md) gives the two left sides of (1) as an
upper rate bound and a lower cost bound, respectively, up to $o(1)$.
The errors are uniform over held programs at any fixed positive
floor, since division is by at least that rate. Thus (1) proves
**both strict comparisons for the same queue policy** for all
sufficiently large horizons along the sequence. Every fixed floor
in $(0,sm)$ is feasible for both classes, by keeping a fixed maximum
matching if necessary. For equal finite scaled ages one can take
any fixed floor strictly between zero and $sm+z(U-sm)$.

Without a usable spare, $U=sm$. A fixed held matching already
achieves that limiting rate. No algorithm can exceed it by a
nonvanishing amount, even with current reports, by counting live
admissions plus at most one blocked admission per relay and constant
stretch. The spare condition is therefore also necessary for a
persistent strict delivery gap against the full held class at
interior feasible floors.

## A strict reversal with both senders feasible

Take the complete two-source three-relay graph with independent fair
bits. Require $5/4$ deliveries per slot. Here $m=2$, $s=1/2$,
$U=V=11/8$, and $P=34/11$. At common age $ar\to\log(4/3)$ the
limiting bounds are

| Controller | Deliveries per slot | Attempts per delivery |
|---|---:|---:|
| One queue policy | $11/8$ | at most $34/11$ |
| Every feasible held program | at most $41/32$ | at least $22/7$ |

Maximum held throughput is attained in the limit and exceeds the
floor by $1/32$. The queue rate advantage is at least $3/32$ and
its cost advantage at least $4/77$. In fact the same simultaneous
ranking holds throughout
$\log(6/5)<\alpha<\log(3/2)$. These endpoints are sufficient.
They need not be the first or last ages giving a reversal.

At $ar\to0$ the optimum held price at the **same** floor is three.
For $b=3$ every feasible queue policy pays at least
[three plus $1/35$](matching-queue.md) in the limit. The improvement
at positive delay cannot be attributed to a change of target,
traffic, graph or spatial interference law.

## A one-source example with the original spatial law

Use one source with three neighbors and the [original mask
weights](queue-rate.md). Here $U=31/32$ and a pair gives
$V=13/16$ since both chosen exits fail with probability $6/32$.
For common $\alpha=\log 2$ the held ceiling is $47/64$ and the
price lower bound is $10/3$. The queue policy on the pair delivers
$13/16$ at price at most $42/13$. Both meet a floor of $2/3$.
This example retains the correlated failures while permitting both
senders to wait. The original three-command experiment had no such
action.

The proof combines the matching and delay inequalities with the
explicit testing policy above. The general strict separation and
limit arguments are in prose. No claim is made for a network with
arbitrary hop count, a controller that delegates fresh choices, or
independent decentralized nodes unable to observe the relevant
queues.

## An entirely finite separation

There is a finite version on the **same** complete two-source
three-relay graph with fair independent bits and a floor of $5/4$.
All offers are counted and the queues start empty. Use $b=3$,
$r=1/65536$, common age $19000$ and **any** $E\ge 268435456$.
These are sufficient mathematical parameters without calibration
to an installation. One queue policy has strictly higher expected
deliveries than any held policy and costs **less than $25/8$** per
delivery. Every held policy meeting the floor costs **more than
$25/8$**. A held policy meeting the floor exists.

Use $H=3E$ and unnormalized expected counts throughout this section.
The exact retention $p^{19000}$ lies between $47/64$ and $3/4$.
The [finite Lean proof](../../lean/Causeway/Spare.lean) checks this
with integer powers. The following bounds explain its hypotheses.

* Test all three exits in each block of 512 epochs as above. With
  at most two slots per test and one setup for the matching, the
  first seven slots suffice. Clipping the last block can only reduce
  this allowance. On a block without a redraw, the live matching
  count at its start is attained thereafter. Compare on **all**
  blocks to repeating the initial live matching count, whose
  unconditional mean is $11/8$. Charge up to two lost deliveries
  per slot for a spoiled block, at most $3072$ per redraw. With
  $N=\lceil E/512\rceil$, $R=E/65536$, queue deliveries $Q$ and
  attempts $T$, this gives
  $11H/8\le Q+14N+3072R$ and $2T\le4Q+3H$.
* For held deliveries $Y$, let $U'$ count admissions into live relays
  and $X'=3(1+E/65536)$ bound blocked admissions. The expected number of live edges
  in the chosen matchings summed over slots is at most $41H/32$ by the
  posterior formula before accounting for setup. Thus
  $Y\le41H/32+X'$ and $Y\le U'+X'$. The posterior of any selected
  exit is at most $7/8$, so $8U'\le7(Y+J)$ for rejections $J$.
  For attempts $W$, [the finite balance](matching-held.md) gives
  $3Y+J\le W+\epsilon$ with
  $\epsilon=6H/65536+18\cdot65536$.
* A witness uses a maximum matching preserving the live count of
  the dated mask available from stationary monitoring, with a fixed tie order. Before setup and occupancy,
  its expected successful opportunities are at least
  $(1+3(47/64)/8)H=653H/512$. Startup, changes of the dated mask
  and current redraws together lose at most $2(1+2E/65536)$ of
  these opportunities in expectation. Each event costs at most one
  slot per source. This lower bound still exceeds $5H/4$.

Theorems `blocks`, `feasible` and `both` check the resulting finite
implications after clearing a common mass, including
$T Y<W Q$. The held price uses `AgedGraph.premium`. The probability
estimates and the reduction from the graph to those hypotheses
are the arguments above. The bounds apply to randomized policies
by conditioning on the private seed for the linear estimates before
imposing the floor on the means.

## Connected nodes

- Uses [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Uses [The full cost and delivery boundary for a held matching on any bipartite graph](matching-held.md)
- Uses [A graph scaling law for stale reports](aged-graph.md)
- Uses [The optimal queue sender has three operating regimes](queue-rate.md)
- Enables [The price of a delivery guarantee](../../causeways/rate.md)
- Enables [Replaying the delivery-floor and graph results](../oracles/rate-audit.md)
- Enables [When does a first-slot wait save attempts?](../../anchors/spare.md)
- Enables [When one queue policy beats every eligible held policy on both measures](spare-joint.md)
- [Research index](../../INDEX.md)
