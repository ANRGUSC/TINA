---
id: "proof-held-rate"
title: "The least pooled cost of a held route at a delivery floor"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-rate", "proof-segments", "sea-epoch"]
enables: ["proof-price-cross", "proof-queue-rate", "hybrid-idle", "proof-matching-held"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/HeldRate.lean", "theorems": ["Routing.HeldRate.slope", "Routing.HeldRate.copy", "Routing.HeldRate.fresh", "Routing.HeldRate.relabel", "Routing.HeldRate.rows", "Routing.HeldRate.shrink", "Routing.HeldRate.deficit", "Routing.HeldRate.accumulated", "Routing.HeldRate.chord", "Routing.HeldRate.support"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/held_rate.py", "command": "python scripts/experiments/held_rate.py", "last_exit_code": 0}]}
extension_hooks: ["H58"]
---

# The least pooled cost of a held route at a delivery floor

**Every fixed floor below $31/32$ is eventually slack for the held
sender.** Even an unrestricted minimizer of pooled attempts per delivery
delivers a fraction tending to $31/32$. For fixed $c>0$, maximizing
the exact expected delivery count adds at least $5/93$ attempts per
delivery in the limit.

Use the [three-relay experiment](segments.md) with $H=3E$, redraw
probability $r=c/E$, stationary monitoring and positive integer report
ages of maximum $a$ satisfying $ar\to0$. This includes all fixed $c$
with $a=o(E)$. The sender sees only dated bits and its own
commands. Write $y=\mathbb E Y$ and $P=\mathbb E T/y$, including the
one recovery. For $0\le\rho<31/32$, minimize $P$ subject to
$y\ge\rho H$. Every held policy admits at least once. The floor
$31/32$ itself is infeasible at every finite horizon. Here is a
short form of the [held loss bound](segments.md). Add the change
in $h=\mathbf1_{x=0}(|q|-3)$ to each epoch's loss, starting from
zero. Here $x$ is the mask and $q$ the terminal queues. Subtract
three for every dead epoch. The first adjusted loss has mean at
least $(15-3)/32$, since a nonempty mask missing A costs at least
one and the storage credit on a dead mask is at most three.
On copies the adjusted loss is nonnegative by storage balance.
On fresh draws the mean is at least $(30-3)/32$ from nonempty
masks blocking the chosen exit and the possible storage credit.
Since $h\le0$, $y\le93E/32-12/32$.

Set $m(x)=(1-e^{-x})/x$ with $m(0)=1$, and put
$$
 Z(c)=\frac{101}{416}+\frac{15}{16}m(c/2)
        +\frac{20}{13}m(13c/16)-\frac{55}{32}m(c).
$$
Then the minimum at the floor satisfies
$$
 \boxed{P_E^{\rm held}(\rho)=P_H(c)+O(1/E+ar),\qquad
 P_H(c)=2+\frac{95-90m(c/2)+Z(c)}{93}.}
$$
The error is uniform at each fixed floor. The three example floors
$1/2,3/4,9/10$ therefore give the same limits. Even when $c=Er$
diverges while $ar\to0$, the formula applies. The minimum then
tends to $38999/12896=3.024116\ldots$.

| $c$ | Enclosure of $P_H(c)$ | Lower bound on $\liminf P$ among delivery maximizers |
|---:|---:|---:|
| $0$ | $64/31$ | $64/31$ attained in the limit |
| $1/8$ | $[2.094125279174,2.094125279175]$ | $2.149712022749$ |
| $1$ | $[2.270138328425,2.270138328426]$ | $2.335271763815$ |

## A benchmark that keeps the retries

Index epochs by $t=0,\ldots,E-1$. Write $d_t$ for the indicator of
an empty live set and $k_t$ for the number of occupied lanes after
the epoch. Compare with an ideal count $k_t^*$ using the same dead
indicators. Start at $k_0^*=d_0$. Copies leave the count fixed. Before
a fresh redraw expose
$$
 b=k_{t-1}^*+1-d_{t-1}
$$
lanes, and keep exactly the number of them blocked by the new mask.
For a live old mask the extra lane represents the command to a working
exit. A dead mask already has an occupied target to use.

The benchmark awards three admissions on a nonempty mask and none
on a dead one. Its overhead per epoch is
$$
 g(k,d)=3k+2d+\mathbf1_{d=1,\ k=1}.
$$
The benchmark charges three failures per resident. On a dead mask
a single full lane means three rejections after the first fill.
With at least two full
lanes the sender can change between them every epoch, cutting
rejections to two. Define
$$
 Y_* = 93E/32,\qquad G=\sum_t\mathbb E g(k_t^*,d_t),
 \qquad \lambda=G/Y_*.
$$
These are comparison totals. They omit transient setup and admission
effects, which we bound below.

### Computing the benchmark

The redraw law has weights $(1,5,5,5,5,5,5,1)/32$ on masks in binary
order. Counting blocked lanes among the first $b$ gives the transition
matrix of $k^*+1-d$ at redraws, with rows and columns $1,2,3$,
$$
 \frac1{32}\begin{pmatrix}17&15&0\\6&21&5\\1&15&16\end{pmatrix}.
$$
Initially this variable is one. Write $u=1-r/2$, $v=1-13r/16$,
$p=1-r$. A redraw keeps half the exposed lanes in expectation.
Stationarity gives $\mathbb E d_t=1/32$, so
$32\mathbb E k_t^*=31-30u^t$. The middle column gives
$\Pr(k_t^*+1-d_t=2)=15(1-v^t)/26$. Subtracting from the mean and
total mass gives
$$
 f_t=\Pr(k_t^*+1-d_t=1)=101/416+(15/32)u^t+(15/52)v^t .
$$
For $z_t=32\Pr(k_t^*=1,d_t=1)$ we have $z_0=1$ and
$z_{t+1}=p z_t+r f_t$. Hence
$$
 z_t=101/416+(15/16)u^t+(20/13)v^t-(55/32)p^t,
 \qquad
 93\lambda=95-90\overline{u^t}+\overline{z_t},
$$
where the bars average over the $E$ dates. This includes $r=0$.
Replacing the average of $(1-x/E)^t$ by $m(x)$ costs at most $2/E$
uniformly for $0\le x\le E$. For $x>0$ the difference is
$(e^{-x}-(1-x/E)^E)/x$. For $x\ge E/2$ use $1/x$. For $x<E/2$ use
$\log(1-x/E)\ge-x/E-(x/E)^2$ to bound it by $xe^{-x}/E$.
Thus $2+\lambda=P_H(c)+O(1/E)$.

The function $P_H$ increases strictly. With
$w(x)=-m'(x)=\int_0^1 t e^{-xt}\,dt$ positive and decreasing,
$$
 93 P_H'(c)=(1425/32)w(c/2)-(5/4)w(13c/16)+(55/32)w(c)>0.
$$

## Why hedging against a hidden change cannot lower the ratio

Let $A=\mathbb E(J+F)$, counting rejected first hops and failed exits.
The [packet ledger](../sea/epoch.md) gives $P=2+A/y$. Let $N_t$ be
one if the preceding mask was nonempty and the new command targets
an already occupied lane. Set $N_0=0$, $K=\sum_t\mathbb E N_t$ and
$B=1+(E-1)r$. For every held policy the following finite bound holds,
even given the full past masks, queues and private seed.
$$
 A-\lambda y\ \ge\ \frac{2}{31}(Y_*-y)+\frac{13}{31}K+L
       -\left(9+6(\lambda-2/31)\right)B. \tag{1}
$$
Here $L$ is the total expected positive excess of $g(k_t,d_t)$ over
$g(k_t^*,d_t)$ in the coupling below.

**Slot charges.** Let $I_t$ count a newly filled blocked target and
$B_t$ indicate a redraw, with $B_0=1$. Use $y_t$ for admissions. On
every path,
$$
 \begin{aligned}
 J_t+F_t&\ge g(k_t,d_t)+2N_t-2I_t-3B_t,\\
 y_t&\le 3(1-d_t)-3N_t+I_t+3B_t.
 \end{aligned}
$$
Indeed $F_t\ge3k_t-I_t$ since setup may delay a new resident by one
slot. On a copy, a full target rejects at least twice. On a dead
copy with one full lane and no new fill, that lane must be installed
and rejects three times. A new fill on a dead copy can save one
more rejection. At redraw the allowance of three covers the change
of mask, since a full target still rejects at least twice if the
new mask is dead. Each fixed segment creates at most three new
residents. Thus $\sum I_t\le3\sum B_t$.

**Common thinning.** At a fresh redraw, order the actual lanes with
the occupied set and commanded lane first, counting their union once.
Use one draw in this order for both the true system and the benchmark,
which takes the first $b$ lanes. Exchangeability and strictly positive
ages make this a valid coupling given the past. In particular the
command is fixed before the new mask. On a copy the actual count
cannot decrease. On a draw the shortfall in the number of exposed
lanes is at most $(k_{t-1}^*-k_{t-1})_+ + N_t$. Half of any such
shortfall survives in expectation.

Set $D_t=\mathbb E(k_t^*-k_t)_+$. We have $D_0=0$ and
$$
 D_t\le uD_{t-1}+(r/2)\mathbb E N_t,
 \qquad D=\sum_tD_t\le (1-u^{E-1})K.
$$
The sum follows by geometric summation. The charge $g$ increases
by two or three per extra resident on attainable counts. Combining
the bounds gives
$$
 A\ge G+2K+L-3D-9B,\qquad y\le Y_*-3K+6B.
$$

**Price of an occupied target.** We have $2/31\le\lambda\le32/31$
from $g(k_t^*,d_t)\ge 6d_t$ and the benchmark formula with
$z_t\le1$. Pairing opposite dates gives
$2\overline{u^t}\le1+u^{E-1}$, so $93\lambda\ge50-45u^{E-1}$.
At $\tau=\lambda-2/31\ge0$ the coefficient of $K$ in the bound on
$A-\tau y$ is at least
$$
 2+3\tau-3(1-u^{E-1})\ge 13/31 .
$$
Subtract $(2/31)y$ to obtain (1).

## A policy using only complete reports

At epoch $t$ take the mask dated $s=t-a$ and replay traffic through
$s$ from the known commands and complete reports. Use empty queues
if $s<0$. Ignore newer bits.

* If the reported mask is nonempty, keep the installed lane if live
  there and otherwise take its first live lane.
* If it is dead, take a lane full at $s$, preferring one different
  from the current installation. If none was full, take A.

First suppose there is no redraw between $-a$ and 0, and successive
traffic redraws are at least $a$ epochs apart. The initial count is
$d_0$. At a redraw the policy uses a live lane of the old mask if
possible, and otherwise an occupied one. Its exposed size is exactly
$b$. Until the new mask becomes complete the commands either keep
this same previously live lane, or use lanes full under the old
dead mask. All are in the original exposed set. None can create
an extra blocked resident on a copy. Once the new mask is complete
the rule chooses a live lane or an already occupied lane. Induction
gives $k_t=k_t^*$ on these paths. This covers a gap of exactly
$a$ between redraws since the older mask has just arrived at the
second command date.

The exceptional histories need only be charged until the next fresh
draw of the all-live mask. That draw clears both counts immediately,
and every command keeps both at zero on subsequent copies. If the
next redraw is at least $a$ epochs later the preceding argument
resumes. A redraw among the $a$ initial boundaries has probability
at most $ar$. For $j\ge1$ the event of a traffic redraw at $j$ within
less than $a$ epochs of an earlier traffic redraw has probability
at most $ar^2$. Later all-live draws occur independently at rate
$r/32$. At any date $t$ the probability of an initial redraw
or a close pair still awaiting such a reset is at most
$$
 ar+\sum_{j=1}^t ar^2(1-r/32)^{t-j}\le33ar.
$$

On the complementary event the counts match. The actual charges
then agree with the benchmark outside epoch 0 and the $a+1$ epochs
starting at each redraw, since the installed route has settled
and a full lane is changed only if another one is available.
Each difference is bounded by 12 per epoch on any path. Consequently
$|A-G|+|y-Y_*|=O(1+Ear)$. The policy meets any stated floor for
all sufficiently large $E$ and has ratio $2+\lambda+O(1/E+ar)$.
By (1) every unrestricted ratio minimizer has
$Y_*-y=O(1+Ear)$ and achieves the claimed expansion. The same
inequality forces $y/H\to31/32$ for any sequence within $o(1)$
of the optimum ratio.

## Why exact delivery maximization costs more

### A bound from the initial dead history

Let $P_E^{\max}$ be the smallest pooled cost among policies maximizing
$y$. For every fixed $c>0$,
$$
 \liminf_{E\to\infty}P_E^{\max}
 \ge P_H(c)+\frac5{93} m(31c/32). \tag{2}
$$
For $c=0$ use a live lane if possible, otherwise keep A until the
last two epochs, then choose B and C. For $E\ge3$ this maximizes
deliveries and changes only a bounded number of attempts relative
to the benchmark. Its limiting ratio is $64/31$.

To prove (2), fix a deterministic delivery maximizer. A randomized
one is supported on such programs up to null sets. On the history
of entirely dead reports all three lanes must be used by $O_C(a+1)$
epochs for $0<c\le C$. To see this, consider an interval of $h\ge2$
consecutive commands along this history that all retry lanes used
before the interval, with some lane $j$ still unused throughout.
At its start $s$, if all reports so far are dead, replace just that
command by $j$. Thereafter simulate the original program on its own
virtual command history. The reports are unaffected.

On the event $H_s$ that every mask from $-a$ through $s$ really was
dead, the change earns one admission. The next original target is
full, so the different installation costs no extra admissions
regardless of that next mask. Both a stay at a full target and a
change lose the first offer before the exit is attempted. An extra resident at $j$ can cost at
most one later admission because the first resulting rejection
removes the discrepancy. If the first redraw within the remaining
$h-1$ epochs makes $j$ live, even that cost disappears. The original
command on the redraw date still retries a previously used lane
because no bit from the date is available. This gives a strict gain
on a conditional event of probability $(1-p^{h-1})/2$.

A trigger outside $H_s$ requires a redraw among the last $a$
boundaries and has probability at most $ar$. A loss there is at
most nine admissions, allowing six for two epochs and one per
possible remaining queue discrepancy. Thus optimality implies
$$
 \frac{(1-31r/32)^{a+s}}{64}(1-p^{h-1})\le9ar.
$$
For fixed $0<c\le C$ and $a=o(E)$ the first factor stays bounded
below by a positive constant depending only on $C$ for large $E$,
and $1-p^{h-1}\ge(h-1)r p^E$. Since $r>0$, $h=O_C(a+1)$.
There are at most two maximal retry intervals before filling the
third lane. This proves the assertion, including cases where
a candidate program omits a lane until the horizon.

On $H_t$ after these initial epochs the actual count is three and
the benchmark count is one, even if a dead mask has been redrawn.
The excess is $g(3,1)-g(1,1)=5$. Hence
$$
 L\ge \frac5{32}\sum_{t=0}^{E-1}(1-31r/32)^{a+t}-O_C(a+1).
$$
Now (1) and $y\le Y_*$ imply (2). The exact optimizer for deliveries
must make early use of storage on a long dead run, even though
postponing the fills to the end works when a redraw is impossible.

### A stronger bound from all dead periods

For $r>0$ and $\eta=a(r+1/E)\to0$, including fixed positive $c$
and diverging $c$ with $ar\to0$, we obtain
$$
 P_E^{\max}\ge 2+\frac{101-90m(17c/32)}{93}
                       -O(\sqrt\eta). \tag{3}
$$
The leading lower bound exceeds $P_H(c)$ by at least $5/93$ since
$m$ decreases and $Z(c)\le1$. It tends to $287/93$ for $c\to\infty$.
The assumption $r>0$ matters even for sequences with $c\to0$.

**Detection by a feasible deviation.** Fix a deterministic delivery
maximizer. For an integer $h\ge2$ and each $0\le t\le E-h$ consider
a separate one-command change. At decision $t$ put $s=t-a$.
The following test uses only available reports, the command history
and knowledge of the program.

1. Require a dead mask at $s$ and zero for every received bit
   dated later than $s$.
2. Extend the complete masks through $s$ by dead masks and replay
   traffic up to the start of $t$. Let $Q$ be the resulting
   occupied set. Require $1\le |Q|\le2$.
3. Continue the original program under this dead extension, feeding
   the bits on their prescribed dates. Require all $h$ commands
   from $t$ through $t+h-1$ to belong to $Q$.

On passing the test replace the command at $t$ by the first lane
outside $Q$, then simulate the original program as before. Let $U_t$ be
the event of passing with all masks from $s$ through $t$ actually
dead. On this event $Q$ is correct. The same deviation argument
gives a conditional mean gain of at least $(1-p^{h-1})/2$. The future
redraw flags and fresh draws are independent of $U_t$. All prescribed
commands up to and including a first redraw in the window agree
with the dead extension, since no current bit is available. Passing outside
$U_t$ requires a redraw within the last $a$ boundaries. Optimality
therefore gives
$$
 \Pr(U_t)\le\frac{18ar}{1-p^{h-1}}.
$$

Suppose $d_t=1$ and $k_t<3$. In the absence of a redraw from
$s+1$ through $t+h-1$ and of a new fill from $t$ through $t+h-1$,
the test must pass with $U_t$ true. The simulated mask is then
correct throughout, and every command retries a lane that was
occupied at the start of $t$. A fill occurs in at most $h$ such
windows, and $\sum_t\mathbb E I_t\le3B$. Including the last
$h-1$ dates by their full mass gives
$$
 \frac1E\sum_t\Pr(d_t=1,k_t<3)
 \le \frac{18ar}{1-p^{h-1}}+(a+h)r+\frac{3hB+h}{E}
 =O(\sqrt\eta).
$$
For the last step take $h=\lfloor\sqrt{a/(r+1/E)}\rfloor$.
Then $h\to\infty$, $h(r+1/E)\le\sqrt\eta$,
$a/h=O(\sqrt\eta)$ and $1-p^{h-1}\ge(h-1)r(1-hr)$.

**Carrying the additional residents forward.** Compare with a second
count $k_t^{\rm full}$ which equals three on every dead mask. On
nonempty masks initialize it at zero at date 0, leave it unchanged
on copies, and use the same common thinning on redraws with exposure
$k_{t-1}^{\rm full}+1-d_{t-1}$. Let $D_t^0,D_t^+$ be the expectations
of $(k_t^{\rm full}-k_t)_+$ restricted to dead and nonempty masks
respectively, including the event probabilities. We just proved
$\sum_t D_t^0=O(E\sqrt\eta)$. Also $K=O(1+Ear)$ since the policy
maximizes deliveries, the complete-report policy supplies
$y\ge Y_*-O(1+Ear)$, and $y\le Y_*-3K+6B$.

A specific exposed lane is blocked on a nonempty redraw with
unconditional redraw mass $15/32$. Thus $D_0^+=0$ and
$$
 D_t^+\le (1-17r/32)D_{t-1}^+
         +(15r/32)(D_{t-1}^0+\mathbb E N_t).
$$
Summation gives $\sum_t D_t^+\le(15/17)(\sum_t D_t^0+K)$.
The slot charges and the upper slope of three for $g$ therefore
give
$$
 A\ge \sum_t\mathbb E g(k_t^{\rm full},d_t)-O(E\sqrt\eta).
$$

Put $M_t=32\mathbb E k_t^{\rm full}$. A redraw gives three residents with
probability $1/32$ from the dead mask. The nonempty masks add
$15/32$ times the preceding mean number of exposed lanes. Thus
$$
 M_0=3,\qquad
 M_t=pM_{t-1}+r\left(3+\frac{15}{32}(M_{t-1}+31)\right)
     =33-30(1-17r/32)^t .
$$
The scaled mean charge is $3M_t+2$. Average over dates, apply
$y\le Y_*$ and the geometric estimate to get (3). This comparison
leaves open the exact pooled cost among delivery maximizers when
$c>0$.

## Checks and scope

[HeldRate.lean](../../lean/Sea/HeldRate.lean) checks both local
inequalities against three-slot replay, the redraw distribution by
exposed size, the matrix and the common thinning deficit. It proves
the geometric accumulation for arbitrary horizon and the algebra
of (1) after clearing denominators. The stochastic coupling,
report-based construction, passage to the limit and deviation
argument are supplied here.

[held_rate.py](../../scripts/experiments/held_rate.py) compares a
six-state recursion with the formula for each geometric mode. For
$E=1,2,5,12$ and $r=0,1/(8E),1/E,1$ it independently minimizes the
margin of (1) with $L$ omitted, granting the first mask and all
past masks. It replays the causal policy on all 4,096 sequences
of four masks with three redraws spaced exactly $a$ apart for
$a=1,2,3,7$. The script also tests an all-live reset from arbitrary
queues, the extra fill and repayment under shared commands, the
$15/32$ thinning factor and the second count recursion. It encloses
the example values by integrating the alternating exponential series
through degrees 24 and 25.

## Connected nodes

- Uses [When can a private coin save attempts?](../../anchors/rate.md)
- Uses [One crossing at every horizon of at least two epochs](segments.md)
- Uses [What one held relay command costs](../sea/epoch.md)
- Enables [A single price crossing below a critical delivery fraction](price-cross.md)
- Enables [The optimal queue sender has three operating regimes](queue-rate.md)
- Enables [A free idle in place creates two more optimal search policies](../hybrid/idle.md)
- Enables [The full cost and delivery boundary for a held matching on any bipartite graph](matching-held.md)
- [Research index](../../INDEX.md)
