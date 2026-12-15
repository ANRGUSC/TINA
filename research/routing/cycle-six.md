# How stale reports change the price of delivery

**A single queue policy can deliver more and spend fewer transmissions
per delivery than every held controller meeting the target.** The
[graph theorem](nodes/proofs/joint-graph.md) gives sufficient conditions,
an explicit age threshold and a finite example. When reports arrive
quickly, the cost ranking can reverse at exactly the same load.

[Worked packet example](causeways/rate.md) · [Simultaneous comparison](nodes/proofs/joint-graph.md) · [Proof index](INDEX.md) · [Next questions](FRONTIER.md)

## Two sources, three relays, one target

Each source offers one packet per slot and can reach every relay.
Each relay holds one packet. Exits retry every slot, including setup.
A mask of working exits persists for a three-slot epoch. It is redrawn
independently with probability $r$ at each boundary, otherwise copied.
On a redraw the exits work independently with probability $1/2$.
The **queue** sender coordinates from pre-slot occupancies and its own
history. The **held** controller gets every link report after $a$
epochs, can optimize using all previous reports and commands, and
holds a matching for the whole epoch. It gets no additional undelayed
queue or service feedback. Both can idle. Changing a route may consume
one offer.

Require **1.25 deliveries per slot** in expectation across the two
sources. Count both hops, rejections, failed retries and one final
recovery. The price is expected data attempts divided by expected
deliveries. Take $E\to\infty$, $r\to0$ and $Er\to\infty$.

| Scaled age $ar$ | Held controller | Queue-only controller |
|---|---|---|
| Tends to zero | Can deliver $11/8$ at price $3$ | Every eligible policy costs at least $3+1/35$ in the limit |
| Tends to $\log(4/3)$ | At most $41/32$ deliveries per slot and price at least $22/7$ | One policy delivers $11/8$ at price at most $34/11$ |

Both controllers can meet the target in both rows. In the second row
the same queue policy gains at least $3/32$ deliveries per slot and
saves at least $4/77$ attempts per delivery in the limit. These are
bounds. The exact cost under intermediate delay is still open.

The [finite proof](lean/Causeway/Spare.lean) checks the implications
of explicit packet and observation bounds for $r=1/65536$, age
19,000 epochs and $E\ge268435456$. This is a sufficient horizon for the proof. Deployment thresholds
would need separate measurements.

## What generalizes

* On a finite bipartite source–relay graph let $m$ be maximum
  matching size, $s$ the common live probability and $U$ the mean
  maximum matching size into the live set. For common scaled age
  $ar\to\alpha$, [optimal held throughput](nodes/proofs/aged-graph.md)
  tends to $sm+e^{-\alpha}(U-sm)$. The excess above $sm$ halves
  every $\log(2)/r$ additional epochs of delay to leading order.
  A finite calculation handles unequal ages and correlated failures.
* With independent common-$s$ exits, [queue feedback](nodes/proofs/matching-queue.md)
  buys exactly $sm$ aggregate deliveries per slot at limiting
  price $1+1/s$. The result also describes the vector of source
  guarantees. [Timely held matching](nodes/proofs/matching-held.md)
  can pay that price up to $U$. A prefix calculation gives the full
  cost curve for unequal exit availabilities.
* With more than $m$ usable relays, common $0<s<1$ and all singleton
  live sets possible, [one spare suffices](nodes/proofs/joint-graph.md)
  for a persistent simultaneous advantage at large enough scaled age.
  This result allows correlated exits.
* [Finite information states](nodes/sea/rate-general.md) give an
  approximation of the entire achievable region under separate
  regularity assumptions. At $r=c/E$ the error is $O(E^{-1/3})$.
  Interior delivery floors inherit that bound. The top feasible
  rate can behave differently.

![Two experiments on delivery prices and delay](rate.svg)

## One source and the original command menu

The left plot uses the earlier three-relay law, with mask weights
1 on empty and full and 5 otherwise. A sender must choose a relay.
There is no free idle. The [optimal queue schedule](nodes/proofs/queue-rate.md)
allocates time to waiting by changing routes, using one lane and
searching. The [optimal held cost](nodes/proofs/held-rate.md) is
independent of the fixed positive delivery floor below $31/32$
in the rare-redraw limit with fixed positive ages.

* For a floor below $3107936/5651407\approx54.994\%$ the
  [limiting price curves cross once](nodes/proofs/price-cross.md)
  as $c=Er$ grows. At half rate the crossing lies between
  64.99554532 and 64.99554533. At or above the critical floor,
  held is cheaper at every finite $c$. A [fixed-probability
  comparison](nodes/proofs/fixed-rate.md) and [finite bounds](nodes/proofs/sharp-fixed.md)
  cover other regimes.
* [Giving only the queue policy a true idle](nodes/hybrid/idle.md)
  moves the many-redraw cost boundary to about 83.256%. This
  asymmetric diagnostic shows why the menu matters. The graph
  comparison above gives **both** classes the option to idle.
* For **delivery** instead of price, with two age-one reports,
  the scaled crossing drops from 0.185318 to 0.172201 when the
  third report reaches [age two](nodes/proofs/slow-short.md).
  It stays there for all larger sublinear ages, then falls with
  [proportional delay](nodes/proofs/slow-limit.md) until it reaches
  the no-report plateau near 0.099667.

## Reproduce and inspect

From `research/routing` with Python 3.12 and Lean 4.19.0 run

```sh
python3 scripts/experiments/rate_frontier.py --epochs 2 --copy 1/2 --floor 1/2
python3 scripts/experiments/queue_rate.py --scale 65 --floor 1/2
python3 scripts/experiments/aged_graph.py
uv run python scripts/verify.py --clean
```

The [finite optimizer](nodes/proofs/rate-frontier.md) returns
feasibility, the minimum pooled price and the attaining program keys and
mixing probabilities. The [independent replay](nodes/oracles/rate-audit.md)
and [verification receipt](.rising-sea/verification.json) distinguish
Lean-checked implications and packet proofs, exact numerical checks
and written proofs of the stochastic and limiting arguments.

These are controlled routing models. A packet lost to setup, a full
buffer rejection and a failed exit are different events. A higher
delivery rate need not mean fewer tail drops alone. Queue-only
matching here allows coordination. It does not establish a universal
ordering of BCP, CTP and centralized deployments.

[Reusable results](HOOKS.md) · [Research workflow](skills/rising-sea-research-engine/SKILL.md) · [Checkpoint](.rising-sea/state.json) · [Previous delay results](cycle-five.md) · [Three metrics](cycle-four.md) · [Controller information](cycle-three.md) · [Admission on graphs](cycle-two.md) · [Initial routing comparisons](cycle-one.md)

## Follow-up

The [next cycle](README.md) resolves the one-spare frontier and separates the price and simultaneous thresholds. The [new delay law](nodes/proofs/spare-plateau.md) also closes the low-floor question on arbitrary matching graphs.
