---
id: "proof-return-gap"
title: "A strict gap after a silent redraw on three correlated relays"
state: "S7"
track: "hybrid"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-16"
depends_on: ["anchor-return", "proof-multi-graph", "proof-matching-queue"]
enables: ["oracle-return-audit", "causeway-return", "proof-age-mask", "sea-age-price"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/ReturnFlag.lean", "theorems": ["Routing.ReturnFlag.Batch.sum", "Routing.ReturnFlag.silent", "Routing.ReturnFlag.advance", "Routing.ReturnFlag.extend", "Routing.ReturnFlag.Mean.sum", "Routing.ReturnFlag.constant", "Routing.ReturnFlag.floor", "Routing.ReturnFlag.trigger", "Routing.ReturnFlag.separation"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/ReturnExample.lean", "theorems": ["Routing.ReturnExample.positive", "Routing.ReturnExample.roundOne", "Routing.ReturnExample.roundTwo", "Routing.ReturnExample.atPair", "Routing.ReturnExample.failedReturn", "Routing.ReturnExample.losses"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/return_gap.py", "command": "python scripts/experiments/return_gap.py", "last_exit_code": 0}]}
extension_hooks: []
---

# A strict gap after a silent redraw on three correlated relays

One source can use $A$ or $B$. A second source can use only $C$.
On each common draw use three independent fair bits with probability
$1/4$, and otherwise choose uniformly which two relays work. The law
has full support and each label works with probability $5/8$.
Each particular live mask has mass $1/32$ except the three pairs,
which have mass $9/32$ each.

Use the [matching queues](matching-queue.md) with optional idling, free
changes, automatic retries, terminal recovery and no redraw signal.
Each epoch after the first redraws with probability $r$ and otherwise
copies. Take $r\to0$, $Er\to\infty$ and maximize $2y-f$ in expected
deliveries and failed exits per slot. As usual suppress first-hop
rejections. The [labelled bound](multi-graph.md) follows a prescribed
copy schedule through its first disagreeing batch on a fresh draw,
including the whole schedule if nothing changes.

| Slots | Labelled bound | Queue optimum | Gap |
|---:|---:|---:|---:|
| $2\le b\le4$ | $377/176$ | $377/176$ | $0$ |
| $5\le b\le9$ | $(587b-170)/(256b)$ | $(587b-170)/(256b)$ | $0$ |
| 10 | $11403/5120$ | $285/128$ | $3/5120$ |

**Ten is the first integer epoch length with a strict gap for this graph,
law and reward.** The same local return test fails at every length
checked here. Through nine slots the offending state has no tight
predecessor. At ten slots an optimal queue sender
uses $C$ on opening even when delaying it would improve the labelled
score. The upper bound below applies to arbitrary histories, private
coins and time-dependent rules.

## The queue policy

Always test $C$. Each full relay tests itself, so use a first hop only
when vacant. In the first group let $h$ count full relays at the start of
the epoch.

* If $h=0$, test one remembered working label, starting with $A$.
* If $h=1$, the resident retries. For $b\le4$ also send to the
  other label on opening. For $5\le b\le10$ leave that position idle.
* If $h=2$, both retry.

If just one label was tested and it failed, try the other in slot two.
When a working label is found, use it for the remaining slots and
remember it. Break ties arbitrarily. If both fail their retries continue.

At the end of this epoch $h$ and the remembered label are settled until
the next redraw. The transition law of $h$ on a fresh mask depends
only on the number of opening tests in its group. Either single test
has the same law by symmetry.

| Opening tests | Next $h=0$ | Next $h=1$ | Next $h=2$ |
|---|---:|---:|---:|
| One | $10/16$ | $5/16$ | $1/16$ |
| Two | $5/16$ | $10/16$ | $1/16$ |

All entries are positive. The invariant distribution $\pi$ applies
to settled epochs since independent copies only add a self-loop. For
example, the redraw kernel contracts differences in laws by a fixed
factor below one through its common mass at $h=2$. With copies the
mean transient error is $O(1/(Er))$. Charge bounded errors on the
initial and redraw epochs. In settled epochs
$$
 y=5/8+1-\pi_2-\mathbf1_{b\ge5}\pi_1/b,\qquad
 f=3/8+\pi_1+2\pi_2 .
$$
The first terms use the unconditional marginal of $C$. No independence
between the two groups is required.

| Slots | $\pi$ | $y$ | $f$ |
|---:|---:|---:|---:|
| $2\le b\le4$ | $(80,85,11)/176$ | $25/16$ | $173/176$ |
| $5\le b\le10$ | $(155,85,16)/256$ | $25/16-85/(256b)$ | $213/256$ |

In particular the ten-slot point is $(783/512,213/256)$.

## Exact labelled certificates

Write $(F,L)$ for the failed and working sets tested since the latest
actual draw. Use letters for sets and $0$ for the empty set. Write
$g$ for the labelled bound in the table and $V$ for a bias with
$V(0,0)=0$. A hold $a$ earns $R_a$ on the old mask and produces fresh
marks $X_a$ at the first mismatch or the end. A probe of an unmarked
label $i$ gives marks $X_i$ under the current conditional law.
Define the two slacks
$$
 H(x,a)=g+V(x)-R_a-\mathbb E V(X_a),\qquad
 D(x,i)=V(x)-\mathbb E[V(X_i)\mid x].
$$

The [exact check](../../scripts/experiments/return_gap.py) gives the
18 bias entries up to interchanging $A,B$. It uses $2640V$ for
$b\le4$, a pair $u,w$ with $3840V=u+w/b$ for $5\le b\le9$,
and $15360V$ for ten slots. All slacks are nonnegative and every
state has a tight row. These equalities give the optimum of the
labelled program by its invariant-flow argument. To check every tie,
the script computes the best **two distinct** hold scores with their
multiplicities. For each possible slot action add the full copy reward
and the masses times the biases of all fresh masks first disagreeing
in that slot. Recurse on the remaining slots and cumulative union on
the agreement path. At the end include the remaining agreement mass.
After fixing an action the score shift is constant, so a third distinct
suffix score cannot enter the top two. The script compares the count
of tight strings with a list replayed directly on all eight masks.
It does this for every integer $2\le b\le10$, from 174 strings across
states at two slots to 64,790,874 at ten. The check includes arbitrary
switching and idle positions.

At $X=(0,AB)$ the only tight rows for each length repeat $A$
or repeat $B$. A silent redraw under repeated $A$ leaves $Z=(0,A)$.
At $Z$ the only tight row probes $C$. Interchange $A,B$ for the other
choice.

| Slack | Two slots | Ten slots |
|---|---:|---:|
| $D(X,C)$ | $7/10$ | $7/10$ |
| $D(Z,B)$ | $83/220$ | $1/4$ |
| Least hold slack at $Z$ | $1/2$ | $1/2$ |
| Least positive hold slack at $X$ | $83/352$ | $5/32$ |

For every $2\le b\le9$ all tight holds outside $X$ observe $C$ in
the opener. The two tight holds at $X$ each observe just one label.
No tight probe enters $X$ either. The slack $D(Z,B)$ is $83/220$
through four slots and $3/20+1/b$ from five through ten, and the
other possible predecessor is symmetric. Thus the local failure
does not affect these shorter epochs.

At $U=(AB,C)$ delaying the send to $C$ until slot two has slack
$2/b-7/32$ for $2\le b\le9$. At nine slots this is just $1/288$.
The gain $7/32$ in the fresh continuation is the probability $10/32$
that both retries succeed times $D(X,C)=7/10$. With one successful
retry the subsequent probe of $C$ is tight, and with none the delayed
schedule observes $C$ anyway. The cost of the missed send is $2/b$.

At ten slots, suppose the old live mask is exactly $\{C\}$. Among
the eight compatible mark states only $U$ has a tight hold.
Its unique tight plan lets both residents retry alone on opening,
then sends to $C$ in all nine remaining slots. Opening with $C$ as
well has slack
$$
 c=3/160.
$$
Every other non-tight hold at these eight states has slack at least
$c$. A fresh draw with $A,B$ both live causes an immediate mismatch
under the tight plan. Both retries succeed and the marks become $X$.
This event has probability $10/32$, including the all-live mask.

## Keeping the slack in the arbitrary-history bound

Hereafter $b=10$. At the start of each epoch after the first, fix the
private tape and consider what the sender would do on a copy. If this
would test only marked labels, call it a hold. Otherwise call it a
new test. Which case applies is determined by the past true marks,
observations and tape, since the path is prescribed up to its first
unmarked test. Define a nonnegative charge $J$ over the horizon.

1. On a redraw charge $H(x,a)$ for a hold, or one for a new test.
2. On an actual copy charge $D$ for each newly tested label. After
   the first disagreeing batch of a redraw starting with a hold,
   charge $D$ for each additional newly tested label. Use any fixed
   order inside simultaneous batches and update marks after each
   label in this accounting. Charge no probe in the first disagreeing
   batch itself or on redraws starting with a new test.

Write $S$ for the average expected score. Then
$$
 S+\frac{\mathbb E J}{rE}
 \le g+O\left(r+\frac1{rE}\right).                         \tag{1}
$$
Indeed, condition on the tape, previous flags and observations, keeping
unseen bits under their conditional law. Each counted probe cancels
its expected bias increment. In a hold epoch the conditional mean of
the bias change plus the charge is therefore
$r(\mathbb E V(X_a)-V(x)+H(x,a))=r(g-R_a)$. The actual expected
reward differs from $R_a$ by $O(r)$. In a new-test epoch copies
cancel and the redraw contribution is bounded by $O(r)$, including
the unit charge. After division by $r$ this case costs only $O(1)$
per occurrence. Each such actual copy adds at least one mark, so the
expected number of new-test epochs is at most $3(1+Er)/(1-r)$.
Sum and telescope the bounded bias to obtain (1). This calculation
uses conditional laws only before selecting the subsets of paths
charged below.

## A cost that no hidden policy avoids

Take $n=\lceil2/r\rceil$. Call a redraw with old live mask exactly
$\{C\}$ a trigger, ignoring the last $n$ epochs as possible triggers.
We allocate at least $c$ in conditional expectation from $J$ to each
trigger. A new test or a non-tight hold already pays this much. For a
tight hold the two successful retries lead to $X$ with probability
$10/32$. Condition on this event and keep the tape fixed.

Imagine no further draws for $n$ epochs. Let $T$ be the first test
of $C$ on this path, counting the remainder of the trigger epoch
as time zero. Put $T=\infty$ if it is not tested in the interval.
Until that test this path is identical for either value of the
unobserved bit at $C$. The future flags and fresh masks are still
independent of the prescribed path.

* If $T\le n$, use only paths with no further redraw in those $n$
  epochs. The test pays $D(X,C)=7/10$, whether it occurs just after
  the mismatch or in a later copy. The conditional mean available
  is at least $(7/10)(1-r)^n$.
* If $T>n$, use only paths with at least two more redraws in those
  $n$ epochs. At the first the old marks are $X$ and the copy path
  avoids $C$. A non-tight hold costs at least $5/32$. A tight hold
  repeats one label, say $A$. With probability $5/8$ it still works.
  The sender sees the identical history until it tries $B$ or the
  second redraw arrives. True marks are now $Z$. Testing $B$ on
  an intervening copy costs $1/4$. If this test first occurs on the
  hypothetical copy at the second redraw, its new-test charge is one.
  If it still does not occur, the second redraw has a hold at $Z$
  costing at least $1/2$. In particular the expected payment on
  these flag dates is at least $\min(5/32,(5/8)(1/4))=5/32$.

The two conditional lower bounds tend to
$$
 \frac7{10}e^{-2},\qquad \frac5{32}(1-3e^{-2}).
$$
Both exceed $3/50$ since $7<e^2<8$. Multiplication by $10/32$
therefore covers $c$ for all sufficiently small $r$.

No charge was used twice. On paths paying after the trigger, the first
following redraw has an old mask containing both $A,B$. Where payment
continues to the second redraw, its old mask contains the successful
repeated label. None of these intervening epochs can be another
trigger. On the discarded paths allocate zero. The old live mask has
the stationary law regardless of the policy, so the expected trigger
count is $(E-1-n)r/32$ for $E>n+1$. By (1),
$$
 \limsup S\le \frac{11403}{5120}-\frac{3}{160\cdot32}
 =\frac{285}{128}.
$$
The queue policy attains this value. Dependence within a fresh mask
is essential to this example. It leaves the independent-bit return
question separate.

[ReturnFlag](../../lean/Sea/ReturnFlag.lean) checks the two probability margins and final separation arithmetic after clearing denominators. [ReturnExample](../../lean/Causeway/ReturnExample.lean) checks the separate two-round obstruction. The conditional allocation to disjoint intervals and the rare-redraw limit are written arguments.

## A strict price error at a specified delivery floor

The difference in score translates into a difference in **attempts per delivery at the same floor**. At ten slots the labelled program predicts $6611/2603$ at $\rho=7809/5120$. Every queue policy at that floor costs at least $348/137$, a gap of at least $1/2603$.

To compute the labelled point, keep the three-state policy for the pair $A,B$. Delay $C$ by one slot at $U$ and omit it at $X$ only. To settle on a new draw, complete the required tests through the first mismatch. Test the remaining label of the pair if no working one has been found. Then test $C$ if still unknown, except at $X$. This last choice uses the true reset of the marks after silence, information unavailable to a queue sender. The [script](../../scripts/experiments/return_gap.py) checks all 16 holds against all eight fresh masks.

The count of failures in the pair has the same transition law as before. The new settled state is $U$ exactly on mask $\{C\}$, of probability $1/32$. It is $X$ exactly after $U$ followed by a draw with $A,B$ live. Thus the missed deliveries are one tenth per visit to $U$, plus one at $X$ if $C$ actually works. The avoided failures occur at $X$ when $C$ is blocked. This gives
$$
 y_L=\frac{783}{512}-\frac1{32}\left(\frac1{10}+\frac1{32}\right)
     =\frac{7809}{5120},\qquad
 f_L=\frac{213}{256}-\frac1{32}\frac9{32}=\frac{843}{1024}.
$$
Here $2y_L-f_L=11403/5120$, so the labelled support bound is tight.
For any upper bound $2y-f\le g$ with $g>0$, price at $y\ge\rho$ is at least $4-g/\rho$. Apply this first with the labelled gain and then with the true gain $285/128$. At the slightly higher floor $783/512$ the true policy itself attains equality, so **the exact queue price there is $664/261$**. We have only a lower bound on the true price at $7809/5120$.

## Connected nodes

- Uses [Can a sender keep the same schedule after silence?](../../anchors/return.md)
- Uses [An exact certificate for hidden changes on a matching graph](multi-graph.md)
- Uses [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Enables [Independent replay of the queue price and report-age results](../oracles/return-audit.md)
- Enables [Can an unchanged queue hide a reason to switch relays?](../../causeways/return.md)
- Enables [What a live mask saves over queues](age-mask.md)
- Enables [What the failure counts imply about price](../sea/age-price.md)
- [Research index](../../INDEX.md)
