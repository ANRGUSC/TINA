---
id: "proof-queue-epochs"
title: "When remembering the last exit test is optimal"
state: "S4"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-three", "oracle-epochs"]
enables: ["proof-epoch-entry", "proof-segments", "anchor-rare", "proof-rare-local", "proof-rare-general", "oracle-rare", "proof-equal", "proof-rare-special", "proof-rare-law", "direct-rate-memory", "proof-fixed-early", "proof-fixed-rate", "proof-queue-rate"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Recency.lean", "theorems": ["Routing.Recency.stable", "Routing.Recency.fee_loss", "Routing.Recency.sample", "Routing.Recency.drop_bound", "Routing.Recency.checked"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/QueueBounds.lean", "theorems": ["Routing.QueueBounds.denominator", "Routing.QueueBounds.positive", "Routing.QueueBounds.first", "Routing.QueueBounds.offsets", "Routing.QueueBounds.redraw_identity", "Routing.QueueBounds.reduced_x", "Routing.QueueBounds.reduced_g", "Routing.QueueBounds.recurrence", "Routing.QueueBounds.mix", "Routing.QueueBounds.redraw_bounds", "Routing.QueueBounds.advance_box", "Routing.QueueBounds.invariant", "Routing.QueueBounds.cubic_nonnegative", "Routing.QueueBounds.elevate", "Routing.QueueBounds.row_iff", "Routing.QueueBounds.worst_prefix", "Routing.QueueBounds.worst_value", "Routing.QueueBounds.square_iff", "Routing.QueueBounds.residual_iff", "Routing.QueueBounds.threshold_iff", "Routing.QueueBounds.four_gain", "Routing.QueueBounds.sign_iff", "Routing.QueueBounds.exceptional_cubics", "Routing.QueueBounds.bracket", "Routing.QueueBounds.repair_iff", "Routing.QueueBounds.witness_iff"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/queue_epochs.py", "command": "python scripts/experiments/queue_epochs.py", "last_exit_code": 0}]}
extension_hooks: []
---

# When remembering the last exit test is optimal

Start with priority A, B, C. Stay if the installed queue is empty or
all queues are full. Otherwise switch to the first empty queue in the
list. **After admission, move the occupied lanes to the front, preserving
order within both groups.** This uses only the pre-offer queues and the
chosen action. At the next decision it ranks empty lanes by how recently
they were observed live.

Let $C_E$ be expected drops under this **recency rule**, and $Q_E$ the
minimum over all causal rules with the same queue observations. In the
[three-relay model](../direct/relay-hold.md), continued for $E$ traffic
epochs of three slots with no intermediate drain,

$$
\begin{aligned}
 E=1,2 &\quad\Longrightarrow\quad Q_E=C_E\text{ for every }p,\\
 E\ge3 &\quad\Longrightarrow\quad
 Q_E=C_E\ \Longleftrightarrow\
 p\ge\zeta=\frac{131-16\sqrt{67}}{3}\approx0.01145188335 .
\end{aligned}
$$

The small exception has a physical explanation. Two full relays can
make it worth wasting an offer on the installed one while watching
both drain. This matters with exactly six offers left and a very low
probability of copying the previous mask. At higher persistence the
simple list already supports optimal choices over the entire horizon.

## What can be inferred from the queues?

Each relay holds one packet, all start empty and A starts installed.
A change loses one offer. A stay admits the offer unless its relay is
full. Each occupied relay then tries its exit, including during setup.
Write $i$ for the installed lane, $q$ for the occupied set and $j$ for
the command. The loss is $\mathbf1\{j\ne i\text{ or }i\in q\}$.
The set $T$ tested by service is $q$ on a change and $q\cup\{i\}$
on a stay. With live set $m$, the next queue is $T\setminus m$ and
$j$ becomes installed. Recovery delivers remaining residents once at
the end, so counting rejections and setup losses suffices.

Write $\mu(m)=w(m)/32$, with weight 1 on the empty and complete live
sets and 5 on the other six sets. The first traffic mask has law $\mu$.
A boundary copies with probability $p$ and draws independently from
$\mu$ with probability $r=1-p$. A redraw can repeat the old mask.

Fix any attainable history, allowing arbitrary earlier actions.
Maintain the list even when earlier actions differ from the rule.
Consider the mask that served the most recent slot. Conditional on the
last redraw time, including the initial sample as a possible origin,
its law is $\mu$ restricted to two conditions.

1. All currently full lanes are dead.
2. An initial segment of the empty lanes in priority order is live.

Indeed, further condition on the history before that draw. Every test
since then recorded a bit of the same mask. The observed queues specify
all those bits because the tested set is known. A compatible candidate
mask reproduces the same observations, hence also the same commands.
Every full lane was tested in the last slot. Every tested lane now
empty must have worked. The promotions put every lane tested since
the draw ahead of every untested one. These are all the restrictions,
and the draw was independent of the earlier history. Forgetting its
time gives a mixture of these restricted laws. An impossible component
can be discarded.

Inside an epoch this describes the current mask. On its first slot
apply one copy-or-redraw transition to this mixture. At the first
traffic slot take $q=\varnothing$ and prefix length zero, since
$\mu$ is stationary. Randomized policies are covered by conditioning
on their independent private randomness.

## A continuation calculation with 21 cases

We compare one alternative command followed by recency against recency
throughout. Neither controller sees the true mask. For computing future
cost under the fixed rule it is convenient to **condition** on the mask
that just served. At a boundary let $c=|q|$ and $f=\mathbf1\{i\in q\}$.
All full lanes were dead. Record the last mask as an integer $z$ on the
empty lanes, with the empty installed lane first if there is one, then
the other empties in list order. The first bit is least significant.
There are six pairs $(c,f)$ and 21 triples $(c,f,z)$.

For a representative of each pair, put the $c$ full lanes last in
A, B, C order. Install A if $f=0$, C otherwise. Run three slots of the
rule for each mask $m$. Record the resulting loss $d$ and destination
triple $a$. The representative row at $m=z$ gives the transition on a
copy. Averaging its eight entries with weights $w$ gives the redraw
transition. To verify sufficiency, `check_classes` compares every
physical state against its representative. All $3\cdot8\cdot6=144$
states agree on the weighted distribution of $(d,a)$ after a redraw.
All $486$ combinations with a compatible old mask agree individually
on a copy. The empty continuation costs zero. These transition identities
therefore prove sufficiency for the rule by induction for every number
of remaining epochs.

Let $H_n$ be expected loss over the next $n$ whole epochs conditional
on a triple. Subtract the value of $(0,0,1)$ on nonzero masks and
the value of $(3,1,0)$ on the zero mask. Denote these differences by
$h_n$. The baseline cancels when two actions face the same current mask.
A complete epoch of recency has only the following destinations.

| Destination $(c,f,z)$ | $h_n$ | Loss and destination on another copy |
|---|---:|---|
| $(0,0,z)$ with $z$ odd | $0$ | 0, unchanged |
| $(1,0,z)$ with $z$ odd | $X$ | 0, unchanged |
| $(2,0,1)$ | $Y$ | 0, unchanged |
| $(2,1,1)$ | $Z$ | 1, then $(2,0,1)$ |
| $(2,1,0)$ | $W$ | 2, then $(3,1,0)$ |
| $(2,0,0)$ | $U$ | 2, then $(3,1,0)$ |
| $(3,1,0)$ | $0$ | 3, unchanged |

Equalities within a row follow from the same copy behavior and the
same redraw class, starting from $h_0=0$. Put $G=Y-X$. Summing
$w(m)(d+h_n(a))$ over the redraw row for each pair gives the following
numerators $A_{cf}$.

| $(c,f)$ | $A_{cf}$ |
|---|---:|
| $(0,0)$ | $16+W+10X+5Z$ |
| $(1,0)$ | $16+20X+5Y$ |
| $(2,0)$ | $17+15X+15Y$ |
| $(1,1)$ | $48+U+20X+5Y$ |
| $(2,1)$ | $48+15X+15Y$ |
| $(3,1)$ | $49+15X+15Y$ |

For any of the 21 triples, let $(d,a)$ be its copy outcome, and let
$b=(0,0)$ when $z\ne0$, $b=(3,1)$ otherwise. Then

$$
 h_{n+1}(c,f,z)
 =r(A_{cf}-A_b)/32+p(d+h_n(a)-3\mathbf1\{z=0\}).
$$

A redraw adds the same mixture of the two baselines on both sides,
and a copy preserves the zero versus nonzero distinction. This explains
why the formula also works for destinations created by a deviation.

## Why a finite calculation covers every horizon

Substituting the seven rows gives $X_1=0$, $G_1=r/32$, and for $n\ge1$,

$$
 Z_n-Y_n=(31+p)/32,\qquad W_n=-(1+31p)/32,\qquad U_n=-1.
$$

For the same range of $n$ the remaining two coordinates satisfy

$$
\begin{aligned}
 X_{n+1}&=pX_n+r\left(10X_n/32-(77-13p)/512\right),\\
 G_{n+1}&=pG_n+r(10G_n+1+5X_n)/32 .
\end{aligned}
$$

Thus $-1/4\le X_n\le0$ and $-1/64\le G_n\le1/16$. The first pair
lies in this rectangle. Inside it the two redraw expressions lie in
$[-117/512,-64/512]$ and $[-13/1024,13/256]$, respectively.
Taking convex combinations preserves the rectangle.

Now let $n$ count the **whole epochs after the current one**. Relabel
the current priority as A, B, C. For each installed lane, queue, slot
within the epoch and alternative action, finish the current epoch
under each mask $m$, following the rule after this one decision. With
$(d',a')$ for the alternative and $(d,a)$ for the rule, form

$$
 D(m)=d'-d+h_n(a')-h_n(a).
$$

For every allowed prefix, let $S$ be the compatible masks. The required
test inside the epoch is $\sum_{m\in S}w(m)D(m)\ge0$. On the first
slot replace $D(m)$ inside the sum by
$pD(m)+r\sum_j w(j)D(j)/32$. The omitted normalization is positive.

There are $3\cdot3\cdot2\sum_q(4-|q|)=360$ tests. For $n=0$ use
$h_0=0$. For $n=1$ apply the displayed update to zero. For $n\ge2$
use the four corners for $(X_{n-1},G_{n-1})$ and the formulas for
$Z_{n-1},W_{n-1},U_{n-1}$. The test is affine in the two coordinates
and separately affine in each of three copies of $p$ used in the
calculation.

1. The first copy supplies $Z_{n-1}-Y_{n-1}$ and $W_{n-1}$.
2. The second forms $h_n$ by the update.
3. The third moves from the last mask to the current one at a boundary.

Allow unused copies as dummy variables. Evaluate the eight binary
triples, summing the values with exactly $k$ ones. These four sums
multiply $p^k(1-p)^{3-k}$ by successive affine interpolation.
This gives $360(1+1+4)=2160$ rows and covers the entire rectangle
for every $p$. No extrapolation from sampled horizons is needed.

The exact check finds 2,136 rows with all coefficients nonnegative.
The other 24 have $n=1$ on the first slot, two full lanes including
the installed one, and an alternative choosing either full lane.
For empty-prefix length $\ell=0,1$ their test value is

$$
 \frac{5120p-(60-10\ell)(1-p)^2}{1024}.
$$

The smaller numerator is strictly increasing on $[0,1]$ and vanishes
at $\zeta$. For $p\ge\zeta$, every alternative followed by recency
therefore costs at least recency at every attainable history. Backward
induction proves optimality even for policies remembering the full
history. The induction includes histories following a deviation, which
may reveal different bits. With $E=2$ the exceptional decision could
occur only at the first traffic slot where all queues are empty.
With $E=1$ there is no such decision.

For sharpness when $E\ge3$, let A work for the first $E-3$ epochs.
In the next epoch let A and B fail. The observed actions in that epoch
are A, B, B, leaving both full. C has never been tested, so the only
prefix length is zero. This history has positive probability for every
$p<\zeta$. Staying for one slot and resuming recency then improves on
switching to C. This proves the converse.

## Integer proof and the size of the improvement

[QueueBounds.lean](../../lean/Sea/QueueBounds.lean) starts with the five redraw rows needed at complete-epoch destinations. For copy and redraw weights $a,b$ with $a+b>0$, it multiplies all continuation values by $[32(a+b)]^n$. Theorems `offsets`, `recurrence` and `invariant` derive the two-coordinate update and prove the rectangle bound for every $n$. The finite checks generating the rows and testing the observation classes remain in [queue_epochs.py](../../scripts/experiments/queue_epochs.py).

For $E\ge3$, `exceptional_cubics` and `threshold_iff` reduce the exceptional rows to
$$
3b^2\le256a(a+b)
\quad\Longleftrightarrow\quad
[131(a+b)-3a]^2\le67[16(a+b)]^2.
$$
Taking $p=a/(a+b)$ gives the stated threshold, strictly between $1/88$ and $1/87$.

The history used for sharpness also gives a quantitative bound. Change only the decision described above after $k=E-3$ successful epochs on A, followed by the epoch where A and B fail. The signed change in expected drops is
$$
\frac{5120p-60(1-p)^2}{32^3}\,F_k,
\qquad F_0=1,\qquad
F_k=\frac{1-p}{2}\left(\frac{1+p}{2}\right)^{k-1}\quad(k\ge1).
$$
The first success on A has probability $1/2$. Each further successful epoch has conditional probability $(1+p)/2$. A subsequent failure requires a redraw, contributing $1-p$. Throughout the successes the queues stay empty and the priority order stays unchanged, so this redraw restores the three-epoch calculation. The factor includes only the extra prefix and its required redraw. The three-epoch residual already counts both failures. Theorem `witness_iff` proves the change is strictly negative exactly when the exceptional test fails. Below the threshold its magnitude is a lower bound on $C_E-Q_E$.

## A small independent optimization

For three epochs there is an exact formula even below the threshold.

$$
 Q_3=C_3+\min\{0,5120p-60(1-p)^2\}/32^3.
$$

The exceptional decision at offer four requires a stay on A, a
switch, then a stay on the new route, with both tests failing.
A deterministic policy has at most one such observation history.
Partition the policies by forcing a full or an empty choice there,
allowing histories that never reach it in either class. On $[0,1/64]$
the full-history calculation certifies one attaining rule in each
class. The empty choice uses recency throughout. The full choice stays
at this decision and otherwise uses recency. Averaging their residual
over the first mask divides the unnormalized test by another 32.
Above $1/64>\zeta$ the general proof applies.

The following numerators multiply $p^k(1-p)^{E-1-k}$ and share denominator
$32^E$. A different policy can attain each coefficient minimum.

| $E$ | Independent coefficient minima | Recency | Fixed A, B, C priority |
|---:|---|---|---|
| 2 | 1216, 736 | 1216, 736 | 1216, 736 |
| 3 | 58976, 85184, 26624 | 59036, 85184, 26624 | 59036, 85184, 26624 |
| 4 | 2503500, 5963648, 4403200, 950272 | 2504460, 5963648, 4403200, 950272 | 2514060, 5973248, 4403200, 950272 |

At four epochs the list saves $75(1-p)^2/8192$ drops over fixed
alphabetic priority. This improvement is strict for every $p<1$.

Run [queue_epochs.py](../../scripts/experiments/queue_epochs.py) with
ordinary Python and assertions enabled. `check_classes`, `check_dynamics`
and `check_deviations` implement the exact finite calculations in the
induction. `recency(E)` returns the entire attainable polynomial.
The independent `bounds(E, lo, hi)` propagates unnormalized polynomial
masses on the eight masks. Each action partitions those masses by the
observed post-service queue before the next optimization. It returns
the componentwise minima, one policy optimal at the midpoint, and a
common denominator. On a subinterval the variable is $t$ with
$p=(1-t)\,\mathrm{lo}+t\,\mathrm{hi}$. Equality of the two rows
certifies a single optimizer on that interval. Separate packet-ID
replay checks the listed rules for $E\le4$.

A final control for $E\le4$ minimizes $2T-5Y$, with $T$ total attempts
and $Y$ deliveries including recovery. All coefficient minima are zero.
Switching until the last slot and then staying delivers one packet with
expected cost $5/2$, giving the optimal pooled ratio in these four
cases. The all-horizon argument above concerns drops only.

## Formal coverage

[Recency.lean](../../lean/Sea/Recency.lean) verifies stable promotion and the three [single-epoch inequalities](../sea/three.md) for every priority order. These suffice for comparison with the held policy over any horizon. The claim that recency wins among **all** queue policies in the indicated parameter range uses the exact arithmetic and posterior argument above.

## Connected nodes

- Uses [How much a held controller loses when a mask is redrawn](../sea/three.md)
- Uses [Nine-offer checks of report memory and queue rules](../oracles/epoch-oracle.md)
- Enables [From relay actions to a strict comparison of optimized losses](epoch-entry.md)
- Enables [One crossing at every horizon of at least two epochs](segments.md)
- Enables [What one rare redraw can cost](../../anchors/rare.md)
- Enables [Exact queue loss and its limit under rare redraws](rare-local.md)
- Enables [A limiting crossover for every fixed vector of positive report ages](rare-general.md)
- Enables [Finite brackets through 1,600 epochs and a hidden-date test](../oracles/rare.md)
- Enables [Four occupancy counts when all report ages agree](equal.md)
- Enables [How the five redraw checks connect to packet transitions](special.md)
- Enables [A common dead-time law and different chances of winning](rare-law.md)
- Enables [Are latest queue tests sufficient at every transmission price?](../direct/rate-memory.md)
- Enables [A single queue policy wins through 85 percent copying](fixed-early.md)
- Enables [A higher delivery floor can reverse the winner at fixed persistence](fixed-rate.md)
- Enables [The optimal queue sender has three operating regimes](queue-rate.md)
- [Research index](../../INDEX.md)
