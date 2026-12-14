---
id: "proof-rare-law"
title: "A common dead-time law and different chances of winning"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-segments", "proof-queue-epochs", "proof-tail-epochs", "proof-rare-general", "proof-equal"]
enables: ["proof-stability", "causeway-rare"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/RareLaw.lean", "theorems": ["Routing.RareLaw.segment", "Routing.RareLaw.storage", "Routing.RareLaw.absolute_total", "Routing.RareLaw.continuation", "Routing.RareLaw.repair", "Routing.RareLaw.repair_risk", "Routing.RareLaw.setup_bc", "Routing.RareLaw.after_bc", "Routing.RareLaw.lag_one", "Routing.RareLaw.win_weights", "Routing.RareLaw.mark_weight", "Routing.RareLaw.atom_row", "Routing.RareLaw.atom_total", "Routing.RareLaw.exclude", "Routing.RareLaw.retain", "Routing.RareLaw.fill_bound", "Routing.RareLaw.prefer_empty", "Routing.RareLaw.jammed", "Routing.RareLaw.after_jam", "Routing.RareLaw.full_fee", "Routing.RareLaw.full_lag", "Routing.RareLaw.escape_weights"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/rare_law.py", "command": "python scripts/experiments/rare_law.py", "last_exit_code": 0}]}
extension_hooks: ["H51"]
---

# A common dead-time law and different chances of winning

Use the [three-relay experiment](segments.md) with any fixed positive
integer report ages of maximum $a$. Put $r=1-p=c/E$ with $0\le c\le E$.
Take limits at fixed $c$ unless otherwise stated.
The finite bounds allow this entire range. Unless specified, limits and
uniform first-moment statements fix $c$ and let $E$ grow.
Run an expected-loss optimizer from each class on the **same masks**.
Write $L_R,L_Q$ for their realized losses, $B$ for three times the number
of all-dead epochs and $X_E=B/(3E)$. Set $b=1/32$ and $s=1-b$.

* Both loss fractions converge jointly to $(X,X)$ with mean absolute
  error $O_a((1+c+c^2)/E)$ under an explicit coupling. Every choice of
  optimizers works. The mean of $X$ is $1/32$, but at $c=1$ its median
  is zero and its probability of equaling one exceeds $1.18\%$.
* The losses after subtracting $B$ stay bounded in mean absolute value.
  At every fixed $c>0$, either controller can strictly win with **zero
  dead time** against the other, using recency for the queue controller.
* Even with all ages one, two optimal held policies with identical
  individual loss laws can have different chances of beating that
  same queue rule. The separation persists for every fixed $c>0$.
  The centered pair and its difference therefore have no universal
  limit independent of how optimal ties are resolved.

## The exact finite law

Count $n$ internal redraws among the $E-1$ boundaries after the first
traffic mask, including every redraw that repeats the mask. Thus
$n\sim\mathrm{Bin}(E-1,r)$. The $n+1$ segments have independent masks
with the stationary law. Conditional on $n$, the number $j$ of dead
segments is $\mathrm{Bin}(n+1,b)$. Their lengths and the other lengths
form a uniform positive composition of $E$, since the cuts are a
uniform $n$-subset of $\{1,\ldots,E-1\}$.

For $j=0$ and $j=n+1$, $X_E$ equals zero and one respectively. For
$1\le j\le n$ and $1\le k<E$,
$$
 \Pr(EX_E=k\mid n,j)=
 \frac{\binom{k-1}{j-1}\binom{E-k-1}{n-j}}{\binom{E-1}{n}} .
$$
Arrange the dead segments first by exchangeability and count the two
compositions. Terms outside their possible ranges vanish. Summing the
endpoint cases gives
$$
 \Pr(X_E=0)=s(1-rb)^{E-1},\qquad
 \Pr(X_E=1)=b(1-rs)^{E-1}.
$$

## Two atoms and an explicit continuous part

On $[0,1]$ start with a stationary mask. Redraw independently at the
points of a rate-$c$ Poisson process. Let $X$ be the time with no live
exit. Now $n\sim\mathrm{Pois}(c)$ and $j\mid n\sim\mathrm{Bin}(n+1,b)$.
The atoms at zero and one have masses
$$
 \alpha_0=s e^{-bc},\qquad \alpha_1=b e^{-sc}.
$$
The factor $e^{-c}$ alone would miss redraws preserving the dead or
live status. Conditional on $n$, the sorted uniform redraw times have
density $n!$ on their ordered simplex. Taking differences gives uniform
spacings, so again put the $j$ dead spacings first. For $1\le j\le n$
their sum is the $j$th order statistic of $n$ independent uniforms.
It has law $\mathrm{Beta}(j,n+1-j)$, accounting for all remaining mass.

Write
$$
 w_{nj}=e^{-c}\frac{c^n}{n!}\binom{n+1}{j} b^j s^{n+1-j}.
$$
For $0\le x<1$ the distribution function and, for $0<x<1$, its density
are
$$
 \begin{aligned}
 F_c(x)&=\alpha_0+
   \sum_{n\ge1}\sum_{j=1}^n w_{nj}
   \sum_{k=j}^n\binom nk x^k(1-x)^{n-k},\\
 f_c(x)&=\sum_{n\ge1}\sum_{j=1}^n w_{nj}
   n\binom{n-1}{j-1}x^{j-1}(1-x)^{n-j}.
 \end{aligned}
$$
The inner probability counts uniforms at or below $x$. Each conditional
density is at most $n$, giving $f_c\le c$ and uniform convergence.
The CDF is zero below zero and one at and above one.

The conditional moment of positive integer order $k$ is
$\prod_{i=0}^{k-1}(j+i)/(n+1+i)$, including both endpoint cases,
by integrating the beta density. More directly, two dead indicators
$h$ epochs apart have covariance $bs p^h$ since one redraw removes
the dependence. At continuous separation $u$ the covariance is
$bs e^{-cu}$. Both means are $b$, and
$$
 \operatorname{Var}(X_E)=\frac{bs}{E^2}
 \left(E+2\sum_{h=1}^{E-1}(E-h)p^h\right),\qquad
 \operatorname{Var}(X)=2bs\frac{c-1+e^{-c}}{c^2}.
$$
Use $bs$ at $c=0$. In particular the variance stays positive at every
fixed finite scale.

## How close are the two optimizers?

Define
$$
 K_R=\frac{21+(61a+37)c}{32},\quad K_Q=\frac{24+25c}{32},
 \quad H=bs(c+c^2/2),\quad
 \delta_E=\frac{H+(K_R+K_Q)/3}{E}.
$$
For $i=R,Q$,
$$
 \mathbb E|L_i-B|\le K_i,\qquad
 \mathbb E|L_R-L_Q|\le K_R+K_Q .
$$
Indeed, during a dead segment losses equal offers minus the increase
in storage. For any policy $(B-L)_+\le3j$, and
$\mathbb E j=b(1+(E-1)r)$. The [held witness](segments.md) gives
$32\mathbb E(L_R-B)\le15+(61a+31)c$. For recency the initial cost
including its credit is at most $22/32$. A copy costs at most its
baseline after adjustment, and a redraw at most $22/32$ before
subtracting the fresh baseline mean $3/32$. The terminal credit has
mean at least $1/32$. Hence $32\mathbb E(L_Q-B)\le18+19c$ by optimality.
Add twice the expected storage bound to each signed estimate.

Couple the discrete and continuous masks with the same initial draw.
Split $[0,1]$ into $E$ cells. For each cell except the last, if it
contains Poisson points use the last mark as a discrete redraw at the
right endpoint. Otherwise insert an independent redraw with conditional
probability $(r-1+e^{-r})/e^{-r}$. This lies in $[0,1]$ and makes the
unconditional redraw probability $r$. The inserted redraw probability
per cell is at most $r^2/2$. The monitoring history can be sampled
conditionally on the initial traffic mask.

In cell $t$ numbered from zero, at fractional position $v\in[0,1]$,
the masks still use the same draw unless an earlier cell had an
insertion or this cell already had a point. That exceptional probability
is at most $tr^2/2+rv$. Conditional on the clocks and insertions,
different draws disagree in dead status with probability $2bs$.
Integrating and averaging gives
$$
 \mathbb E|X_E-X|\le 2bs\left(\frac{(E-1)r^2}{4}+\frac r2\right)
 \le H/E,\qquad
 \mathbb E\max_{i=R,Q}\left|\frac{L_i}{3E}-X\right|\le\delta_E .
$$
This bounds the joint Wasserstein distance for the maximum norm.
The two loss fractions have limiting correlation one by boundedness
and positive limiting variance. For $0<\epsilon<\min(x,1-x)$,
$$
 \left|\Pr(L_R\le3Ex,\ L_Q\le3Ex)-F_c(x)\right|
 \le c\epsilon+\delta_E/\epsilon .
$$
Indeed the maximum exceeds its coupled error tolerance with probability
at most $\delta_E/\epsilon$ and a one-sided interval of length
$\epsilon$ costs at most $c\epsilon$. This works for either marginal
too. The endpoint masses describe the **limit** of each loss fraction.
Small positive losses can converge to zero.

For dead time itself a uniform CDF error bound, including the endpoints,
is $2(c+c^2)/E$. An insertion, a cell with multiple points, or a point
in the last cell has combined probability at most $(c^2+c)/E$ by
the union bound and the expected number of point pairs in each cell.
Otherwise moving each point to the right cell boundary preserves both
endpoint cases and changes the occupation by at most $n/E$. Conditional
on $n$, a one-sided threshold error from the interior thus has
probability at most $n^2/E$ by the conditional density bound.
Averaging adds $(c+c^2)/E$.

## Both signs at zero dead time

A useful command comparison works with arbitrary carried packets.
When two held senders use identical future commands and masks, the
extra losses of the first are at most the number of extra occupied
lanes plus one if the installed routes differ and the second sender's
installed queue is empty. Choosing a lane with extra occupancy can cost
one and then removes the difference. Other occupancies cannot create
differences. The first common command aligns the installations.
For the setup to cost an additional loss the second sender must
have stayed on an empty lane.

Change one command from $j$ to $k$ and simulate the original sender
thereafter. This is causal since held senders see no queue feedback.
If $j$ fails and $k$ works the immediate saving is at least one. The
modified queues are a subset of the original ones and the original
installed queue ends full, so no saving is lost later. On any mask
the increase is at most four. The modified charge is at most $2+q_k$,
its extra occupancy at most $1-q_k$ and its extra installation cost
at most one. Thus a command is strictly suboptimal if this correction
works with conditional probability greater than $4/5$.

On a report history constant at a singleton mask through the available
dates, the complete mask $a$ epochs ago is known. All the later
partial reports agree with no redraw, so conditioning on them can
only raise the probability $p^a$ of no redraw in these $a$ transitions.
For $p^a>4/5$ every held optimizer uses that singleton. This argument
applies at each reached history and to randomized optima by conditioning
on their private seeds.

Use the optimal [recency rule](queue-epochs.md) with initial order
A, B, C. For $E\ge2$ and $p^a>4/5$ the following events suffice.

* If only C works throughout monitoring and traffic with no redraw,
  held loses one and recency two. The probability is
  $(5/32)p^{E+a-1}$.
* If only A works initially and the sole redraw is internal to traffic
  and gives B alone, held still uses A on that epoch and loses at least
  two. Recency loses one over the whole run. The probability is
  $(5/32)^2(E-1)r p^{E+a-2}$.

Both probabilities have positive limits when $c>0$. These bounds also hold along sequences of scales converging to a
positive constant, including the mean crossing whenever its scaled
limit is positive.

## Ties change the chance of a strict win

Take ages $(1,1,1)$ so the entire previous mask and the sender's actual
queues are known. Fix $p>4/5$. The comparison above forces a choice
from any nonempty previous live set. If the incumbent works there,
retain it. Indeed, choosing another previously live lane gives the same
distribution of continuations up to swapping those two lanes. Their
queues are empty, the previous mask is unchanged by that swap, and
the chosen queue after a hold depends only on the new mask. Staying
saves one whenever the target works. If the incumbent failed, the
previously live alternatives tie by the same symmetry.

On a known dead mask, after at least one dead epoch, the incumbent
queue is full. Choosing an empty lane when one exists is weakly optimal.
To see this compare a full choice $j$ with an empty $k$. In the latter
experiment interchange $j,k$ in the mask tape and subsequent commands,
which preserves the conditional law. In the common coordinates the
second sender chooses $j$ with that lane empty and $k$ full, paying
setup. It saves one if $j$ fails and breaks even if $j$ works. The
installed routes now agree. The only possible extra resident is on
$k$ if $k$ fails, costing at most one later by the command comparison.
The two failure probabilities agree. This gives a causal continuation
as good in expectation as the original one. With every queue full,
all commands tie since their charges are one on a working target and
three otherwise, and their future laws agree after relabeling.

Hence an optimal sender can start with A, B, C on an initially dead
history and then stay on C. A at the first command is optimal by
symmetry of the empty initial queues and the saving for staying.
Recency fills all three by its second epoch and remains installed on C.

Take $c>0$ and $m=\min(E-3,\lfloor E/(4c)\rfloor)\ge1$. Use two
optimal programs agreeing except on the event $D$ that the monitoring
mask and the first $E-m$ traffic masks were all dead. Its probability
is $b(1-rs)^{E-m}$. This is observable before the remaining $m$ epochs.
At that time both policies and recency have saved exactly three against
the baseline, with all queues full. While the previous masks remain
dead let the first held sender choose C and the second B. Mirror the
rest of the first continuation by interchanging B and C. Both programs
are optimal and have the **same joint law of $(L_R,B)$**. After the
initial full-queue choice even the installed routes correspond by
reflection.

With no further redraw the outcomes tie. With one redraw to a nonempty
mask $x$, the additional recency cost is $1+\mathbf1_{C\notin x}$.
All working queues drain in the first slot and any switch on the next
slot selects a working lane. For the held choice $i$ the additional
cost is $1+3\mathbf1_{i\notin x}$, or $1+2\mathbf1_{i\notin x}$ if
the redraw is on the last epoch. A failed target needs one later
installation if time permits. Redrawing the dead mask leaves a tie.
Thus the first held sender never wins on this event and the second
wins when B works and C fails, of fresh mass $10/32$.

Write $\Delta_E$ for the second minus the first unconditional
probability of strictly beating recency. Even charging every outcome
with at least two redraws against the second sender gives
$$
 \Delta_E\ge \Pr(D)\left[
 \frac5{16}mr p^{m-1}-\binom m2 r^2\right]
 \ge \Pr(D)\,\frac7{64}mr .
$$
The last inequality uses $p^{m-1}\ge1-(m-1)r$ and $mr\le1/4$.
Writing $\lambda=\min(c,1/4)$ yields
$$
 \liminf_E\Delta_E\ \ge \frac{7\lambda}{2048}\exp[-s(c-\lambda)]>0 .
$$
The same proof works for $c_E\to c>0$ with the suffix chosen using
$c_E$. Since losses are integers a strict win can be tested by the
gap being below $-1/2$. The absolute bounds give tightness, and all
subsequential limits of the gap remain integer valued. Consequently
there are distinct subsequential limits for the centered pair and
for the gap. Alternating the choices along a common convergent
subsequence even gives a sequence of optimal programs with no gap
limit. This does not settle convergence for a fixed tie convention.

## What is unique with unit ages?

At ages $(1,1,1)$ and $4/5<p<1$, **every optimal held program has
the same law of $(L_R,B)$** for each finite horizon. The tie effect
concerns the dependence on the other controller.

In the comparison of a full $j$ with an empty $k$ on a known dead
mask, take the continuation following $j$ to be optimal. There is
positive probability of a fresh singleton $j$ and then copies until
the end. In the common coordinates both choices now cost one and
the extra resident on $k$ never causes a loss. Indeed every later
optimal command must stay on $j$. The upper bound charging one for
that resident is strict here, including when no later command remains.
Hence a full choice is strictly worse whenever an empty one is
available. At startup on a dead report, staying on A also saves
strictly with positive probability.

This describes the entire set of possible optimal actions. The
multiple choices on a nonempty report permute previously live,
empty lanes when the incumbent has failed. On a dead report after a
dead epoch, the empty choices permute empty lanes with the full
incumbent fixed. When all queues are full, the incoming installation
does not affect either the current charge or the state after choosing
the new target. In each case swapping tied targets preserves the
conditional law up to relabeling, including the dead indicator.
Backward induction on the remaining epochs gives equality of the
joint laws from every such state. The previous mask, installed route
and queues determine the conditional problem, since the entire mask
history through the previous epoch is then available and the next
mask uses only its predecessor. Taking mixtures covers arbitrary
optimal tie choices depending on history or private randomness.

### A finite description of the limiting pair

Fix a canonical program that retains a known live incumbent, otherwise
uses the first known live lane in A, B, C order, and on a dead report
fills the first empty lane or chooses C if full. For a nonempty
constant mask it installs a working route by the second epoch. On a
dead one three epochs fill all queues and a fourth installs C. Recency
also settles by the fourth epoch. On a nonempty mask its installed
route works by the end of the second epoch by the [copy check](segments.md),
and one more epoch fixes the priority order. On a dead mask it fills
all queues and the order stays fixed.

Draw the Poisson process and its labels as above. For each segment
simulate **four epochs** on its label, carrying forward all state.
For the first held command take the first label as the monitoring
report. Sum the losses less twelve per dead segment. Write $(Z_R,Z_Q)$
for the two results. Further copies add zero centered cost. In
particular the centered pair depends only on the ordered labels.
Conditional on those labels, $X$ has the order-statistic law already
given, with the same endpoint conventions.

For $E\ge4$ the total variation distance between the law of
$(L_R-B,L_Q-B)$ for this pair of rules and that of $(Z_R,Z_Q)$ is at
most $(8c+4c^2)/E$. In the coupling used for the CDF, matching all
redraws in order fails with probability at most $(c+c^2)/E$. Allow
another $r$ for a redraw into epoch zero. A segment shorter than four
epochs requires a flag in the first or last three internal positions
or two internal flags within three positions, of combined probability
at most $6r+3Er^2$. Off this union the centered pairs agree exactly.
Consequently $(X_E,L_R-B,L_Q-B)$ converges jointly to $(X,Z_R,Z_Q)$,
and the marginal convergence of $(X_E,L_R-B)$ holds for **every**
expected-loss optimizer. The centered held marginal also inherits the
total variation bound.

The mirrored dead-prefix construction has an actual joint limit too.
Use the canonical program for its first sender. In the Poisson model
cut at $1-\lambda/c$. Mirror the continuation there if all masks from
the initial draw through the cut are dead. When the cut is zero,
test just the initial mask and mirror after the initial dead run has
filled the queues, before the first redraw. Switching between the two
full-queue installations on a dead stretch has zero centered cost.
For a positive cut there is almost surely no point at the cut, so
rounding the cut to the discrete boundary eventually leaves the same
labels on either side and enough copies for stabilization. At a zero
cut the unmirrored prefix has three epochs and the first Poisson
point, if present, is strictly later. Thus the same coupling gives
convergence in probability of the centered pair to this construction.
The positive win separation proves the two limits differ.

### Strict wins at the mean crossing

For the canonical held rule and A, B, C recency, the [unit-age
crossing](equal.md) gives the following limiting probability intervals.

| Outcome | Lower bound | Upper bound |
|---|---:|---:|
| Held loses fewer | 0.144911507504 | 0.144911507505 |
| Queue loses fewer | 0.083090418545 | 0.083090418546 |
| Equal losses | 0.771998073949 | 0.771998073950 |

These bounds also apply to the limits taken at the finite-horizon
mean crossings. Their scaled parameters converge, and the Poisson
mixture varies continuously with the parameter by uniform tail
control on compact intervals. For each redraw count through nine,
the calculation propagates integer mask weights on the two settled
states and the signed gap. Conditional on one redraw, for example,
the three probabilities are $95/1024,15/32,449/1024$. Multiply each
conditional probability by $c^n/n!$, sum, and divide by the sum of
the same weights without probabilities. Bound all positive terms
using the endpoints of the crossing bracket. The omitted tail of
either sum is at most $c^{10}/[10!(1-c/11)]$ at the upper endpoint.

## A second comparison and reproducible checks

Another pair differs only when the monitoring mask is $\{B,C\}$.
Choose B versus C there and mirror the entire continuation. With no
redraw into epoch zero the initial losses are both one, recency has
installed B and only its A queue is full. On a single later nonempty
redraw the respective additional costs are $3\mathbf1_{i\notin x}$
and $\mathbf1_{B\notin x}$ for held and recency, again replacing three
by two on the last epoch. If B fails, A is either newly drained or
still full, so recency finds a working lane before an untested one.
This gives the same strict win weights zero and ten in units of $1/32$.

Run [rare_law.py](../../scripts/experiments/rare_law.py) for 35 exact
checks of the lattice distribution against a two-state recursion,
outward rational bounds on the Poisson mixture, the crossing table
and a separate exact unit-age Bellman calculation. The code checks
all 1,536 held and 1,152 recency initial-state and mask combinations
for stabilization in four epochs. The dead-time mixture sums through
36 redraws and
bounds each omitted tail by its first term times a geometric factor.
The density uses the tail weighted by $n$. At $E=8,c=1/10$ the
increases in unconditional win probability are between $0.000570190056$
and $0.000570190057$ for the dead prefix, and between $0.004325425588$
and $0.004325425589$ for the second comparison. In both checks the
base policy chooses C on a full known dead state, otherwise the first
minimizer in alphabetical order.

[RareLaw.lean](../../lean/Sea/RareLaw.lean) proves storage for arbitrary
slot tapes, the absolute-error transfer for integer weights, both
endpoint recursions, the command comparisons, the empty-lane bound
under symmetric failure marginals, and the isolated-redraw charges
and strict win weights from the packet model. The causal symmetry
arguments, composition count, probability coupling and real limits
are proved in this note.

## Connected nodes

- Uses [One crossing at every horizon of at least two epochs](segments.md)
- Uses [When remembering the last exit test is optimal](queue-epochs.md)
- Uses [How often can the held policy catch up?](tail.md)
- Uses [A limiting crossover for every fixed vector of positive report ages](rare-general.md)
- Uses [Four occupancy counts when all report ages agree](equal.md)
- Enables [The held route wins more often even when recency loses fewer offers](stability.md)
- Enables [When can a local sender lose more often and still deliver more?](../../causeways/rare.md)
- [Research index](../../INDEX.md)
