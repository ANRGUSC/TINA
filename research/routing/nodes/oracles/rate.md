---
id: "oracle-rate"
title: "Raising the delivery floor can reverse the cost ranking"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-rate", "proof-rate-frozen", "proof-segments", "direct-rate-memory"]
enables: ["proof-queue-support", "proof-rate-frontier", "causeway-rate", "oracle-rate-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/rate_oracle.py", "command": "python scripts/experiments/rate_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Raising the delivery floor can reverse the cost ranking

At two epochs and copy probability $1/2$, the queue controller wins
at a delivery floor of $1/2$ and the held controller wins at $2/3$.
Both floors are feasible for both controllers. **The unique crossing
in the floor fraction is**
$$
 \rho_* = \frac{2059914395}{3605529968} \approx 0.571321.
$$
The queue controller maximizes expected deliveries at these same
parameters. Thus the delivery ranking does not determine the ranking
by attempts per delivery.

Use [three unit queues](../proofs/segments.md), three offers per epoch,
A initially installed, report ages $(1,2,3)$ and the original mask
weights. Count both hops, every rejected first hop, every failed
resident attempt including setup, and final recovery. Put
$y=\mathbb E Y$, $t=\mathbb E T$. The objective is $t/y$ subject
to $y\ge 3E\rho$, with private randomization allowed.

## A six-offer counterexample

The [independent calculator](../../scripts/experiments/rate_oracle.py)
finds the following complete lower chain for queue observations at
$E=2$, $p=1/2$.

| Vertex | $y$ | $t$ |
|---:|---:|---:|
| 0 | 0 | 0 |
| 1 | 1 | $5/2$ |
| 2 | $5/2$ | $107/16$ |
| 3 | $5135/1024$ | $14297/1024$ |
| 4 | $5165/1024$ | $14417/1024$ |
| 5 | $323/64$ | $14453/1024$ |

The held chain has 39 vertices. Its least ratio is
$R=1506145/550902$ at $(275451/65536,1506145/131072)$.
The held point with maximum deliveries and then minimum attempts is
$(17644635/4194304,96724625/8388608)$. The corresponding ratio
$19344925/7057854$ is strictly larger than $R$. For the queue class,
maximizing deliveries first likewise raises both of the following
optima to $14453/5168$.

| Required $y$ | Probability of queue vertex 3 instead of 2 | Least queue ratio | Least held ratio |
|---:|---:|---:|---:|
| 3 | $512/2575$ | $335117/123600$ | $1506145/550902$ |
| 4 | $1536/2575$ | $454301/164800$ | $1506145/550902$ |

**Mixing is necessary.** At $y\ge3$ the unique optimal queue pair
has $y=3$ and $t=335117/41200$. The expectation of an integer count
under any deterministic policy must be dyadic here. All mask paths
have probabilities with denominators that are powers of two. The
odd factors in the reduced denominator of $t$ exclude every pure
policy. The same argument applies to $t=454301/41200$ at $y=4$.

On the segment between vertices 2 and 3 the cost ratio is
$$
 \frac{t}{y}=\frac{7449}{2575}-\frac{4487}{8240y}.
$$
It increases strictly with $y$, and no later point has a smaller
ratio. Setting $y=6\rho$ and equating this expression to $R$ gives
the displayed crossing. The optimum at a floor can only increase as
the floor rises. Through $y=4$ the held policy attaining $R$ remains
feasible. Above 4 the queue optimum already exceeds the ratio at
the held maximum, which bounds the held optimum from above over the
rest of the common feasible range. Below 3 the queue optimum is at
most its value at 3. This proves uniqueness.

## Three horizons at the proposed redraw scales

Each entry compares the minimum ratios, held first and queue second.
Values are rounded to five decimal places after exact optimization.
A dash denotes infeasibility of that controller. The redraw probability
is $c/E$.

| $E$ | $c$ | $\rho=1/2$ | $\rho=3/4$ | $\rho=9/10$ |
|---:|---:|---:|---:|---:|
| 1 | 0 | 2.03797 / 2.59722 | 2.03797 / 2.66204 | — / — |
| 1 | $1/8$ | 2.16229 / 2.59722 | 2.16229 / 2.66204 | — / — |
| 1 | 1 | 3.00000 / 2.59722 | — / 2.66204 | — / — |
| 2 | 0 | 2.05202 / 2.68248 | 2.05202 / 2.71290 | 2.05202 / — |
| 2 | $1/8$ | 2.13582 / 2.68888 | 2.13582 / 2.72037 | — / — |
| 2 | 1 | 2.73396 / 2.71130 | — / 2.77181 | — / — |
| 3 | 0 | 2.05639 / 2.70290 | 2.05639 / 2.72222 | 2.05639 / 2.72866 |
| 3 | $1/8$ | 2.12520 / 2.71174 | 2.12520 / 2.73190 | 2.12520 / 2.73862 |
| 3 | 1 | 2.60075 / 2.75143 | 2.60075 / 2.79312 | — / — |

At $c=1$ and $\rho=1/2$ the cost winner changes between two and
three epochs. Queue observations still maximize deliveries at three
epochs, with $579577/73728$ against $6271994863/905969664$.
These are finite examples. The [frozen frontier](../proofs/rate-frozen.md)
has a separate all-horizon proof.

## Latest test dates can discard a decision-relevant observation

Take $E=3$, $p=1/2$ and use commands A, B, B in the first epoch,
then A, A, B in the second. Require B live in the first epoch and A
live in the second. Consider two histories, distinguished by whether A
failed or worked in the first epoch. In the failure history the first
three post-service queues all contain only A. In the success history
they are empty. All queues are empty after each slot of epoch two
in both histories.

At slot 7 both histories have B installed and identical latest tests.
A worked at slot 5, B worked at slot 3 and C is untested. Yet if A
failed earlier, a redraw was necessary and the conditional probability
that B worked in epoch two is $3/8$. If A worked earlier, the posterior
probability of a copy is $2/3$, so the probability B worked is
$2/3+(1/3)(3/8)=19/24$. The next transition puts the probabilities
of a live B at $7/16$ and $31/48$ respectively.

Force the first command of the last epoch and optimize the remaining
two commands over their queue histories. These are the exact conditional
minimum values of $\mathbb E(T-3Y)$ for that epoch, including recovery.

| A in epoch one | Force A | Force B | Force C | Unique best |
|---|---:|---:|---:|---|
| Failed | $-5/4$ | $-21/32$ | $-3/4$ | A |
| Worked | $-5/4$ | $-143/96$ | $-3/4$ | B |

Thus dates and most recent test outcomes per lane do not suffice for
every reachable continuation, even together with the current queues,
time and installed lane. This example does not show that an optimal
policy from the initial state must reach both histories.

## How the check works

For a deterministic policy keep its integer path-weighted pair and its
actual command tree. A decision takes the lower convex hull of the
union over commands. At an observation combine independent continuation
choices by adding the probability-weighted polygons. Their lower
chains add by merging edges in order of slope. Indeed, at any slope
$\theta$, minimizing $t-\theta y$ over the sum minimizes it separately
in each branch. Equal-slope edges can be taken together. A ratio on
a segment with positive deliveries is monotone or constant. Hence
only feasible vertices and the intersection with the floor need
checking. An initial coin implements an intersection.

* For held actions enumerate all mask words from epoch $-3$ through
  $E-1$. Group them by the entire transcript of dated reports. For
  each command word replay the traffic masks with no queue observation.
  At the last decision minimize within a transcript and a fixed earlier
  command prefix. Then merge children by the preceding report prefix
  and optimize the earlier command. This ordering prevents use of a
  later report at an earlier decision.
* For the queue controller assign integer masses to the eight current
  masks. Each command partitions the masses by the next observed
  queues. Apply a copy-or-redraw step only between epochs. Divide by
  a common integer factor for caching and multiply it back on return.
  Earlier history affects future possibilities through these conditional
  masses, current queues, route and time. No list of latest tests is
  assumed sufficient.
* A separate packet-ID replay follows the chosen trees on every
  positive-probability mask word. It checks the expected totals at the
  delivery maximum and at both endpoints of every reported optimum.
  With three epochs and $0<p<1$ this gives 262,144 held words and
  512 queue words per selected vertex.

Run from the research directory with assertions enabled.

```sh
python3 scripts/experiments/rate_oracle.py
python3 scripts/experiments/rate_oracle.py --epochs 2 --copy 1/2 --plans
```

The JSON gives each lower chain, zero-based vertex indices and the
probability of the right vertex. A null optimum means infeasibility.
With `--plans`, each selected command node is a pair of the lane
bit (A, B, C are 1, 2, 4) and a list of observation-child pairs.
For queues the observation is the occupied mask. The held tree begins
with a report branch indexed by $8m_{-3}+2(m_{-2}\bmod4)+(m_{-1}\bmod2)$.
Each subsequent label is the three-bit word arriving at that decision,
with A in the least significant bit.

## Connected nodes

- Uses [When can a private coin save attempts?](../../anchors/rate.md)
- Uses [Exact attempt costs at every frozen delivery floor](../proofs/rate-frozen.md)
- Uses [One crossing at every horizon of at least two epochs](../proofs/segments.md)
- Uses [Are latest queue tests sufficient at every transmission price?](../direct/rate-memory.md)
- Enables [How to price queue histories using the full mask posterior](../proofs/queue-support.md)
- Enables [An exact finite optimizer for a required delivery rate](../proofs/rate-frontier.md)
- Enables [The price of a delivery guarantee](../../causeways/rate.md)
- Enables [Replaying the delivery-floor and graph results](rate-audit.md)
- [Research index](../../INDEX.md)
