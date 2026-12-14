---
id: "proof-rare-general"
title: "A limiting crossover for every fixed vector of positive report ages"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-rare", "proof-epoch-memory", "proof-segments", "proof-queue-epochs", "sea-rare-residual"]
enables: ["friction-rare", "proof-rare-law", "proof-growing", "hybrid-bracket", "causeway-rare", "oracle-rare-audit", "sea-rate-general"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/RareClock.lean", "theorems": ["Routing.RareClock.deficit", "Routing.RareClock.jensen", "Routing.RareClock.harmonic", "Routing.RareClock.axes", "Routing.RareClock.grid", "Routing.RareClock.matched"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/general.py", "command": "python scripts/experiments/general.py", "last_exit_code": 0}]}
extension_hooks: ["H50"]
---

# A limiting crossover for every fixed vector of positive report ages

In the [three-relay experiment](segments.md) let $p_E$ be the crossing
of optimal expected losses over $E$ traffic epochs. Fix any three
positive integer report ages and let $a$ be their maximum. Then
$$
 \lim_{E\to\infty} E(1-p_E)=c_*,
 \qquad \frac5{61a+57}\le c_*\le\frac5{23}.
$$
There is a finite-state construction of $c_*$ with a provable error
bound. It allows the held policy to change with the horizon. It also
allows repositioning on a dead mask and a different response to the
same redraw at different remaining times.

More precisely, set $r=1-p=c/E$ and subtract $3E/32$ from each
optimum. These centered expected losses converge to functions
$R(c),Q(c)$ uniformly on every compact interval of $c\ge0$.
The function $32e^c(R(c)-Q(c))$ increases by at least $3(v-u)$
between $0\le u<v$. Its unique zero is $c_*$.

## Finite states at vanishing redraw probability

Subtract $3\mathbf1_{m=0}$ from the packet loss in every epoch with
mask $m$. This changes neither controller's information nor its
minimizers. Its expected sum is the subtracted $3E/32$ by stationarity.
For either class write the one-epoch backward operator as
$$
 (T_r f)(s)=\min_j\{d_r(s,j)+P_r(s,j)f\}.
$$
Here $d_r$ is the conditional mean of the centered loss and each $P_r$
is a probability row. The operators are nonexpansive in the supremum
norm. We use two properties of this representation.

1. The state and action sets are fixed and finite. Every row and cost
   is rational in $r$ and has a removable singularity if necessary at
   $r=0$. Write $T_0$ for this right limit, including at histories
   impossible for perfectly frozen masks.
2. For a fixed integer $N$, the iterates $T_0^n 0$ are identical for
   all $n\ge N$. Write $b=T_0^N0$, so $T_0 b=b$.

For the held class, at decision $t$ retain the complete mask dated
$t-a$ and all revealed bits at the next $a-1$ dates. Keep the installed
route and, for each compatible completion of those dates, the current
occupancy obtained by replay. Initially all these occupancies are empty.
This is the [queue table](epoch-memory.md) with the window length
changed. The joint weights of completions and the new mask are products
of $a$ entries of
$$
 K_r(z,m)=(1-r)\mathbf1_{z=m}+r\mu(m),
$$
where $\mu$ is the stationary redraw law. Normalize over the completions
and the new mask. Older reports and the chosen actions convey no further
information about these masks given the complete mask and revealed bits.
On the next observation the oldest unknown date becomes complete.
For each new completion, the corresponding old completion is therefore
known. Update its queues with the [held command](../sea/epoch.md).
This gives the new table without seeing actual services. All histories,
including those after deviations, are covered.

The conditional probabilities are bounded ratios of polynomials with
positive denominators for $0<r<1$. Cancelling common powers of $r$
gives property 1. Even if already revealed bits conflict, all masks
from $t$ forward copy the one at $t-1$ under the limiting law.
Indeed, conditional on any history at $t$ the probability of a redraw
on the next $k$ boundaries is at most $kr$. For finite paths one
may take limits of the conditional transition products. After $a-1$
steps the mask at $t-1$ is fully reported, and all more recent reports
agree with it. From there the limiting evolution is deterministic
given commands, with the constant completion selecting a known queue
vector. For a live set with at least one member, one epoch suffices
to attain the minimum over every positive remaining horizon. Stay on
a live route or switch to one. The cost is zero if already installed on
an empty live relay and one otherwise. On a dead mask the centered
loss telescopes to minus the increase in occupancy. Three epochs
suffice to fill all vacancies. Thus $N=a+2$ works.

For the queue class use [recency](queue-epochs.md), optimal for all
sufficiently small $r$ at every horizon. Evaluate this fixed rule with
the previous mask, installed lane, queues and priority order as state.
The previous mask is used to average the next transition, never as
input to a decision. There is a single action in the operator. The
rows are affine in $r$. For a frozen nonempty mask every trial of a
blocked empty lane fills it permanently. A working installed empty lane
stays in use forever. Even if all queues start full, the live lanes
drain in the first slot. Thereafter any switch selects an empty lane,
which is tried in the following slot. For a dead mask the same trials
fill all queues and the centered cost then vanishes. In either case
three epochs suffice, so $N=3$ works. The initial previous mask has
law $\mu$. For the held states the initial distribution is the
monitoring marginal, a polynomial in $r$.

## Discounted problems approximate a fixed horizon

The following argument works for either operator above. Put
$\delta_r=\|T_r b-b\|_\infty$. By finiteness and property 1,
$\delta_r=O(r)$ and
$$
 L=\lim_{r\downarrow0}\delta_r/r
$$
is a computable nonnegative rational. In each state take the least
right derivative of $d_r+P_r b$ among actions minimizing at zero,
then maximize the absolute values across states. Also
$\|T_r^N0-b\|_\infty=O(r)$ by the fixed number of backups. For
$E\ge N$, nonexpansiveness gives
$$
 \|T_r^E0-T_r^E b\|_\infty
 \le \|T_r^N0-b\|_\infty+N\delta_r=O(r).
$$
Starting at $b$ thus removes the large first few increments.

For $h\ge0$ and $r>0$ define $J_{h,r}f$ to be the unique solution $w$ of
$$
 w=\frac{r}{r+h} f+\frac{h}{r+h}T_r w.
$$
The right side contracts in $w$. Comparing two solutions shows $J_{h,r}$
is nonexpansive in $f$. Also
$$
 \|w-f\|_\infty\le(h/r)\|T_r f-f\|_\infty,
 \qquad
 \|T_r w-w\|_\infty\le\|T_r f-f\|_\infty .
$$
The first inequality follows by inserting $T_r f$ and using
nonexpansiveness. The second follows from $w-f=(h/r)(T_r w-w)$,
with $h=0$ immediate.

For each fixed $h,f$, the limit $J_h f=\lim_{r\downarrow0}J_{h,r}f$
exists. Indeed, at a fixed point select one minimizing action per
state. For each such stationary policy the resulting linear equations
have a unique solution rational in $r$ by contraction and elimination.
The inequalities testing the selected actions are rational too.
There are finitely many selections, so a valid one persists for all
sufficiently small positive $r$. Its solution stays bounded by
$\|J_{h,r}f-b\|_\infty\le\|f-b\|_\infty+h\delta_r/r$.
The rational solution has a finite limit. For rational $h,f$, checking
leading coefficients and cancelling powers of $r$ suffices to find
this limit exactly. Nonexpansiveness gives convergence of each fixed
number of compositions by induction.

To compare $k$ such discounted stages with $E$ deterministic steps,
write $U_n=T_r^n b$, $W_j=J_{h,r}^j b$ and
$A_{n,j}=\|U_n-W_j\|_\infty$. Set $\alpha=r/(r+h)$. Then
$$
 A_{n,j}\le\alpha A_{n,j-1}+(1-\alpha)A_{n-1,j}
 \quad(n,j\ge1),\qquad
 A_{n,0}\le n\delta_r,\quad A_{0,j}\le j(h/r)\delta_r .
$$
Let $S_j$ count failures before the $j$th success in independent
Bernoulli trials of success probability $\alpha$, with $S_0=0$.
The numbers $\delta_r\mathbb E|n-S_j|$ satisfy the same recurrence
with equality by conditioning on the first trial. Their boundary
values are the displayed upper bounds since $\mathbb E S_j=jh/r$.
Induction therefore bounds $A_{n,j}$ by these numbers. This comparison
uses only nonexpansiveness. No horizon information is granted to a
policy.

Take $r=c/E$, $h=c/k$ for $c>0$. The sum of $k$ independent geometric
failure counts has mean $E$ and variance $E+E^2/k$. Hence
$$
 \|T_{c/E}^E b-J_{c/k,c/E}^k b\|_\infty
 \le (\delta_{c/E}/(c/E))\,c\sqrt{1/E+1/k}.
$$
At $c=0$ both approximations start and stay at $b$, taking $J_0$ as
the identity.

## Passing to the limit and locating the crossing

The convergence of $J_{c/k,r}^k b$ as $r\downarrow0$ is uniform for
$c$ in any compact interval at fixed $k$. In fact, subtracting the
two fixed point equations and using nonexpansiveness gives
$$
 \|J_{h,r}f-J_{h',r}f\|_\infty
 \le |h-h'|\,\|T_r f-f\|_\infty/r .
$$
To see this, write both equations as $(r+h)w=r f+hT_r w$,
moving the parameter difference for $w'$ to the right as
$(h'-h)(T_r w'-w')$ in the equation for $w'$. Apply the preceding
residual inequality. Telescoping $k$ applications from $b$ gives a
Lipschitz constant $\delta_r/r$ in $c$, uniformly bounded near zero.
Convergence on a finite mesh now gives uniform convergence. This
also permits $r=c/E$.

Consequently, on $0\le c\le C$, the limsup of the uniform distance
from $T_{c/E}^E0$ to $J_{c/k}^k b$ is at most $LC/\sqrt{k}$.
The sequence is uniformly Cauchy. Its limit $V(c)$ satisfies
$$
 V(c)=\lim_{k\to\infty}J_{c/k}^k b,
 \qquad \|V(c)-J_{c/k}^k b\|_\infty\le Lc/\sqrt{k}.
$$
It is Lipschitz with constant at most $L$. Average with the limiting
initial distributions to get $R(c)$ and $Q(c)$ respectively. This
gives a rational enclosure of each centered optimum at every rational
$c$, taking $k$ square. In particular one can enclose the crossing to
any desired precision by testing pairs of rational arguments of
opposite certified signs.

Finally let $D_E=R_E-Q_E$. For large $E$ on a fixed compact interval,
the [normalized comparison](segments.md) applies to
$F_E(c)=32D_E(1-c/E)/(1-c/E)^E$. Between $u<v$ its increase is at least
$$
 (3E+6)\left(\frac{v}{E-v}-\frac{u}{E-u}\right)\ge3(v-u).
$$
The uniform limit $F(c)=32e^c(R(c)-Q(c))$ inherits this increase.
The frozen value gives $F(0)=-5$. The same finite-horizon estimates
give
$$
 -5+23c\le32(R(c)-Q(c))\le-5+(61a+57)c .
$$
Continuity and strict increase of $F$ give exactly one zero in the
claimed bracket. At any two positive arguments straddling that zero,
the finite differences eventually have the same respective signs as
the limit. The unique finite roots $E(1-p_E)$ therefore converge to it.

## What is checked

[RareClock.lean](../../lean/Sea/RareClock.lean) proves the discrete
comparison by a second route. Put $x=h/r$. Square the recurrence for
$A_{n,j}$ using Jensen's inequality. The majorant
$$
 \delta_r^2\big((n-jx)^2+jx(1+x)\big)
$$
dominates the squared axis bounds and satisfies the same averaging
recurrence with equality. For $x=e/k$, multiply distances by $k$ and
clear all remaining rational denominators on the finite rectangle.
Theorems `deficit` and `jensen` verify the square inequality,
`harmonic` and `axes` check the polynomial and its boundary values,
and `grid` proves the comparison by induction. At $n=e=E$, $j=k$,
`matched` gives the numerator $kE(k+E)$ before division by $k^2$.
The formal proof assumes the distance recurrence and axis estimates.
Their derivation from Bellman nonexpansiveness, the limiting operators
and the uniform convergence argument are given above.

[The exact checks](../../scripts/experiments/general.py) replay the
packet slots and cancel the common power of $r$ in each conditional
row. They verify the frozen backup, the support of all command
branches and the derivative defining $L$. The inconsistent column
counts states with a revealed bit disagreeing with the latest complete
mask. The displayed $N$ is sufficient, with no claim of minimality.

| Controller or ages | States | Inconsistent | $N$ | $L$ |
|---|---:|---:|---:|---:|
| Recency | 64 | 0 | 3 | $113/32$ |
| $(1,1,1)$ | 58 | 0 | 3 | $69/16$ |
| $(1,1,2)$ | 186 | 128 | 4 | $153/32$ |
| $(1,2,3)$ | 490 | 420 | 5 | $99/16$ |
| $(2,2,2)$ | 62 | 0 | 4 | $199/32$ |

At ages $(1,2,3)$ the same graph independently recovers the
[three-epoch optimum](epoch-memory.md) at $p=1/2$, namely
$2856989471/1073741824$ drops. The construction above explains
convergence for every fixed positive age vector independently of these
finite examples.

## Connected nodes

- Uses [What one rare redraw can cost](../../anchors/rare.md)
- Uses [A finite controller can need arbitrarily old reports](epoch-memory.md)
- Uses [One crossing at every horizon of at least two epochs](segments.md)
- Uses [When remembering the last exit test is optimal](queue-epochs.md)
- Uses [From Bellman residuals to a uniform horizon error](../sea/rare-residual.md)
- Enables [Which errors survive the rare-redraw limit?](../friction/rare.md)
- Enables [A common dead-time law and different chances of winning](rare-law.md)
- Enables [How the crossing moves when reporting delays grow with the horizon](growing.md)
- Enables [A certified interval for the scaled crossing](../hybrid/bracket.md)
- Enables [When can a local sender lose more often and still deliver more?](../../causeways/rare.md)
- Enables [Independent replay and proof boundaries for the fifth cycle](../oracles/rare-audit.md)
- Enables [A limiting delivery and transmission region on finite networks](../sea/rate-general.md)
- [Research index](../../INDEX.md)
