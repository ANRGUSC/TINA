---
id: "proof-queue-rate"
title: "The optimal queue sender has three operating regimes"
state: "S6"
track: "hybrid"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-segments", "proof-queue-epochs", "sea-rate-dual", "sea-price-probe", "hybrid-pair-price", "proof-held-rate"]
enables: ["proof-price-cross", "hybrid-idle", "proof-matching-queue", "proof-joint-graph"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/queue_rate.py", "command": "python scripts/experiments/queue_rate.py", "last_exit_code": 0}]}
extension_hooks: []
---

# The optimal queue sender has three operating regimes

In the [three-relay experiment](segments.md), put $H=3E$, $r=1-p$,
$c=Er$ and $q=31/32$. Let $y=\mathbb E Y/H$ count deliveries per
offer, including final recovery. Put $f=\mathbb E(F+J)/H$, counting
failed exits and rejections per offer. The [ledger](../sea/epoch.md)
makes pooled attempts per delivery exactly $2+f/y$. Lost setup
offers reduce $y$. The class here is **every** causal queue-only
policy, with a private seed independent of the environment. No link
reports or redraw flags arrive. Switching every slot is legal.

Take $E\to\infty$, $r\to0$. The following formula is uniform in
$c=Er$, which can even tend to infinity. At every fixed floor
$0<\rho<q$, the optimum subject to $y\ge\rho$ is

$$
 \boxed{2+\frac{L_c(\rho)}{\rho}+o(1).}
$$

The same function gives the least limiting excess $f$ at **exact**
mean delivery fraction $\rho$. The error in the optimum is
$O_\rho(r+1/E)$.

## Computing the curve

For $t\ge0$ define $a=11/16$ and
$$
\begin{aligned}
 X(t)&=(1-e^{-at})/a,&
 Z(t)&=X(t)+\tfrac5{22}(X(t)-t e^{-at}),\\
 D_1&=10X/32,& D_2&=(5X+10Z)/32,\\
 b(t)&=(23+16D_1+6D_2)/31,& I(t)&=\int_0^t b(u)\,du .
\end{aligned}
$$
Both $X$ and $Z$ increase strictly from zero, hence so does $b$
from $23/31$ to $4233/3751$.
Write $\tau$ for the unique root of $b(\tau)=1$. Define
$$
 C_c(s)=qI(cs)/c,\qquad C_0(s)=23s/32,\qquad
 w=\min(1,\tau/c)
$$
with $w=1$ at zero. These three pieces meet continuously.

| Required fraction | $L_c(\rho)$ | One attaining schedule, up to vanishing errors |
|---|---|---|
| $0\le \rho\le qw$ | $C_c(\rho/q)$ | Wait, then search during the last $\rho/q$ of the run. |
| $qw\le\rho\le qw+(1-w)/2$ | $C_c(w)+\rho-qw$ | Search during the last $w$. Use just A for a fraction $2(\rho-qw)$ immediately before that, waiting initially. |
| $qw+(1-w)/2\le\rho\le q$ | $(1-s)/2+C_c(s)$ with $s=(\rho-1/2)/(q-1/2)$ | Use just A, then search during the last $s$. |

**Waiting** means continually changing the installed route with
empty buffers. Every such offer is sacrificed, and no packet enters.
This option is consequential. **Using A** means using no other
relay for admissions. Stay when A is installed and empty. If A is
full, change every slot, otherwise install A. **Searching** means
the [recency rule](queue-epochs.md), except always change when
all queues are full. Thus neither rejections nor additional
unnecessary traffic are needed. No part of the schedule requires
knowing when a redraw happens.

## Why these points are attainable

Before search, a stretch on A gives $y=f=1/2$ per unit of time in
expectation up to bounded costs per constant segment. A is either
working and soon in use or blocked and soon retrying every slot.
On a switch away from a full A, its ongoing attempts reveal its
clearance. To see the bound, on a constant mask one setup suffices
to install an empty A and one stay suffices to test it. Thereafter
the rate is constant. The expected number of segments is at most
$1+c$. At the start of search after a substantial stretch on A, use
A first if clear. If full try B and then C as needed. This is the
same settled result as starting the search on empty queues with
A first. A change near this boundary costs only $O(r)$ in probability.
More explicitly, allow three slots to settle on A before changing
mode. If the stretch is shorter than two epochs, omit it, rounding
the schedule by at most two epochs. A discrepancy at a boundary can
affect the entire remaining run, but its normalized cost is bounded.

Count the failed residents after settling on the current mask.
In order $0,1,2,3$, search begins with row $m=(16,10,5,1)/32$.
At a subsequent isolated redraw the new count has the following rows
$$
 M=\tfrac1{32}\begin{pmatrix}
 16&10&5&1\\6&20&5&1\\1&15&15&1\\1&15&15&1
 \end{pmatrix}.
$$
Indeed every resident and, if possible, the installed empty lane
are tested. If any works the sender uses such a lane. The recency
update makes a newly cleared lane precede any untested one. If all
fail, try the other lanes until one works or all fail. The last row
holds regardless of which lane a full-vector switch installs. Each
new mask is independent of the past. [The test identities](../sea/price-probe.md)
give the rows. After settlement the per-slot pair is
$(\mathbf1_{k<3},k)$, with $k$ failed residents.

For clarity about exceptional close redraws, couple to the chain
that settles immediately. When both systems have settled to the same
count, generate the next mask in the order used by the physical
controller. Equal counts suffice because the fresh law is exchangeable.
Settlement takes at most a constant number of slots on every mask.
A redraw too close to its predecessor can break agreement. A draw
of the all-working mask resets both counts to zero after its first
slot, and the installed lane is live. Charge a fixed number of epochs
after each redraw for transients. At any date the probability of a
previous close pair since the most recent all-working redraw is at
most $\sum_{j\ge0} O(r^2)(1-r/32)^j=O(r)$. Near the initial boundary
allow another $O(r)$ probability. This yields uniform normalized error
$O(r+1/E)$, including rounding of the schedule.

The discrete immediate-settlement chain has transition $I_4+r(M-I_4)$.
At scaled time $t$ its continuous counterpart uses $e^{t(M-I_4)}$.
Its mean failed count is $q b(t)$, and the probability of a nonempty
mask stays $q$. The calculation is given below. On one epoch the
two rows differ by $O(r^2)$ by the exponential series. A common
all-working draw contracts differences of probability rows by at
least the factor $1-r/32$ in total variation for the discrete kernel.
Telescoping gives $O(r)$ error uniformly in elapsed time. Riemann
sum error is also $O(r)$ since the derivative is bounded. This proves
the asserted search cost $C_c(s)$.

## A lower bound that allows arbitrary queue histories

Use a price $\lambda$ and minimize the per-offer score $f-\lambda y$.
All estimates below are uniform for the bounded prices used. We prove
a supporting line at each point in the table. There are two subtleties.

* The first action at a redraw must be chosen before the sender learns
  any new queue outcomes. Later actions can respond within the epoch.
* In a long live stretch it might help to switch at the first slot
  of many epochs, avoiding a blind test exactly when a redraw occurs.
  The next use of the abandoned relay will charge part of this
  apparent saving back to the sender.

For the **analysis only**, mark the lanes tested since the last redraw
and which tested lanes worked. Conditional on all redraw dates so far,
the observed history and the seed, the current mask has the fresh
law restricted to those test results. Fixing compatible masks preserves
the history by induction. The current residents are exactly the tested
failed lanes. Every occupied lane is tested every slot and failed
residents cannot disappear during a constant segment.

Assign value $v_k(t)$ when $k$ lanes are full and a tested live lane
exists. If none is known live, assign

$$
 U_3=v_3,\quad U_2=(5v_2+v_3)/6,\quad
 U_1=(10v_1+5v_2+v_3)/16,\quad U_0=mv.
$$

Here $t$ is the expected number of remaining redraws. Starting empty
before the first test gives $U_0$. With no known live exit the first
test of an untried lane preserves the conditional mean value. When
one is known live, testing another can only increase the value if
$v_k$ is nondecreasing. These facts also hold for adaptive tests.
On a fresh redraw, write $L$ for the number tested on the first
slot. The conditional mean value **after that slot** is $U_0$
if $L=0,1$, $(Mv)_1$ if $L=2$ and $(Mv)_2$ if $L=3$.
This is the [probe calculation](../sea/price-probe.md).
In particular a first-slot admission at a live state with $k$
residents gives $(Mv)_k$. Skipping a possible admission lowers
that continuation by $D_k=(Mv)_k-(Mv)_{k-1}$ for $k=1,2$.
At $k=0$ the saving is zero.

## Building the price and continuation

Choose a duration $u\ge0$ and set
$$
 \lambda=\max\left(b(u),\frac{31b(u)-16}{15}\right),\qquad
 h=\min(0,(1-\lambda)/2).
$$
Up to $u$, set $v(0)=0$ and
$$
 v'=g+Mv-v,\qquad g=(-\lambda,1-\lambda,2-\lambda,3)^T .
$$
The adjacent gaps $v_1-v_0,v_2-v_1,v_3-v_2$ are respectively
$X,Z,(1+\lambda)(1-e^{-t})$. Subtract rows to get
$X'=1-aX$, $Z'=1+5X/32-aZ$. In particular the rows give the
two differences $D_i$ already displayed. Multiplying by $m$ gives
$$
 U_0'=q(b(t)-\lambda),\qquad
 U_0'(u)=h.
$$
The representation $v'(t)=e^{t(M-I_4)}g$ proves the mean-count
formula above. In particular the row giving $k=3$ has mass $1/32$
at every time under this initial distribution.

When $t=u+z$ with $z\ge0$, continue by
$$
 v(t)=v(u)+hz\,\mathbf1+(1-e^{-z})(v'(u)-h\mathbf1).
$$
Then $U_0(t)=U_0(u)+hz$ and $v'+v$ is its value at $u$ plus
$hz\mathbf1$. Each $(Mv)_j$ is at least its value at $u$ plus $hz$,
since $D_1',D_2'$ are nonnegative at $u$. Adjacent gaps do not
decrease. The first derivative and the Lipschitz constant of the
first derivative, and all **differences** among the values, are
bounded by absolute constants independent of $u,t$. These follow
directly from the formulas and $0\le z e^{-z}\le1$.

At a state with no tested success and no new tests, the score before
any rejection charge is $k$ per slot. Write $B_k$ for the fresh
first-slot value when only the $k$ residents are tested. The required
inequality is $U'_k+U_k\le k+B_k$. For $t\le u$, the four slacks
are, in order,

$$
 -U_0',\quad 1-\lambda-2U_0',\quad
 (5\lambda-1-6D_2)/6,\quad 0.
$$

They are nonnegative because the price at $u$ dominates both
increasing functions used to define it at $t$. In particular
$15\lambda\ge7+16D_1+6D_2$. For later times the continuation above
preserves these inequalities. A live state that serves every slot
also has the required inequality $v'_k+v_k\le g_k+(Mv)_k$.

For the remaining cases write $t_0=\min(t,u)$. In a live state,
replacing the full first-slot test by a skipped admission creates
a deficit of at most $D_k(t_0)$ in that last inequality. This uses
$(Mv)_{k-1}(t)\ge(Mv)_{k-1}(u)+hz$ on the extended part.
The following allowances hold at $t_0$.

$$
 \frac{2\lambda}{3}\ge D_1,D_2,\qquad
 \frac{\lambda}{3}+\frac5{32} Z\ge D_1 .
$$

Indeed $D_1\le5/11$, $D_2\le(19/11)D_1$, and $Z\ge X$.
For the two $D_2$ inequalities above use
$12D_2-16D_1\le4$ and $33D_2-32D_1\le14$,
both immediate from these bounds. For the last allowance
$D_1-5Z/32\le5/22<23/93\le\lambda/3$.

## Charging a strategic first-slot switch

Fix the history and seed before an epoch. In a copy epoch a **new
test** is the first use of a previously untested lane in the current
segment. Over the whole run there are at most three such tests per
segment. Also set aside redraw epochs. Outside those epochs the
tested set, successes and $k$ are constant. Call consecutive epochs
with these properties a run. There are $O(1+N)$ runs for $N$ redraws.
A missed admission on a live run costs at least $\lambda$ relative
to full service. Account for misses in groups of three slots.

* Ignore the first epoch of a run at bounded cost. For any later
  first-slot miss, pair it with the second slot if that also misses,
  otherwise with the preceding third slot if that missed. Each
  partner is available to just one first slot. These pairs pay
  $2\lambda/3$ each in the epoch average.
* **Mark** the remaining first-slot misses with $k=1,2$. They have
  admissions on both sides. The sender has switched between distinct
  tested working lanes $i$ and $j$, so $k=2$ is impossible. Write
  $\ell$ for the full lane. The live mask is exactly $\{i,j\}$ in the
  sense that $\ell$ is the only failed lane. For $k=0$ there was
  no deficit.

At mark $d$ look for the first subsequent test of $i$ in this
segment. If there is another mark before the next redraw, that mark
also uses both live lanes, so the test occurs by the next mark's
following slot at latest. At most one mark is unmatched per segment.
The sum over matched marks of the distances in epochs to their tests
is at most $E+$ the number of marks. These counting and feedback
facts are developed [separately](../hybrid/pair-price.md).

Here is the probabilistic step. Fix the private seed. Use histories of
**redraw flags and the masks actually drawn**, retaining flags even
on identical redraws. For each matched mark change just its copy
flag to a redraw of the singleton $\{j\}$. The ratio of probabilities
is $5r/(32p)$. All observations up to the test of $i$ coincide in
the two histories. Indeed $\ell$ still fails, $j$ still works,
$i$ is empty and by construction unused, and no flag is visible.
In the changed history, $j$ was tested successfully in the second
slot. At the later test of $i$, the value therefore jumps by
$v_2-v_1\ge Z(\min(t,u))$, evaluated at that test. It is an
**additional test with a known success**. It occurs in a copy epoch
and may be its first slot. It is outside the fresh first-slot calculation.

This mapping into pairs (history, test) is injective. Read the
latest redraw date at the test, then restore its copy flag. The old
mask and the old actions follow from the earlier draws and the seed.
No two charges use the same positive increment. Unmatched marks lose
at most a constant times $1+N$ in unscaled allowances. The argument
of $Z$ changes by at most $r$ times the waiting distance. Since $Z$
is bounded and Lipschitz, the expected sum of these additional value
increments is at least

$$
 r\,\mathbb E\sum_{d\ {\rm marked}}\frac5{32} Z(\min(t_d,u))
 -O\big(r(1+c)\big).
$$

Here we used $1/p\ge1$, $\mathbb E N\le c$ and $r^2E=rc$.
Together with the single missed admission this covers $D_1$.
The proof does not assume that testing $i$ occurred soon after
abandoning it on every history.

## Summation and optimization

Take $r>0$, $t_d=(E-d+1)r$ at epoch $d$, and let $A$ denote the
assigned value before a step. Sum the actual changes in value,
starting at $U_0(c)$ and finishing at zero. To make the error
accounting explicit, do the tests first with $t$ frozen, then
decrease $t$ by $r$.

1. Conditional on the observed history, past redraw flags and seed, the first
   slot contributes in expectation at least $r(B-A)$, where $B$
   is its fresh mean for the **actual chosen action**. On a copy,
   previously tested lanes leave the value unchanged and new tests
   have nonnegative mean increment. At the initial epoch treat the
   prior as already fresh, so $B=A=U_0$. Further tests have
   nonnegative mean increments by conditioning again. For additional
   tests starting with a known success those increments are pointwise
   nonnegative. Retain every such gain including first slots on copies. The image charges above are a subset.
2. Decreasing $t$ contributes $-r A'(t)+O(r^2)$, with another
   $O(r)$ at each redraw or new-test epoch since the state may
   have changed. There are at most $4(1+N)$ such epochs.
3. Add the actual score $r(F+J-\lambda Y)/3$ counted **by admission**
   in each epoch. For a nonexceptional epoch the score divided by $r$
   is at least $k$ if there is no known success. Otherwise it is
   at least $k-\lambda$ plus $\lambda/3$ per missed admission.
   Even at an exceptional epoch the score and all the required
   drift allowances are bounded by a constant times $r$. Thus the
   inequalities for $A'+A$ and the paired and marked charges apply
   after summation with total expected error $O(r(1+c))$.

It follows that
$$
 f-\lambda y\ \ge\ U_0(c)/c-O(r+1/E),\qquad
 U_0(c)=qI(u)-q\lambda u+(c-u)h \quad(0\le u\le c).
$$
All constants were uniform. For zero redraw probability take
$r\downarrow0$ at fixed $E$ and $u=c\rho/q$, using continuity
for each finite policy.

Choose $u=c\rho/q,\tau,cs$ in the three rows respectively.
Substitution gives $U_0(c)/c=L_c(\rho)-\lambda\rho$ in each.
The slopes are exactly the chosen prices, nondecreasing and
continuous, starting at $23/31$. Thus $L_c$ is convex with
$L_c(0)=0$ and $\lambda\ge L_c(\rho)/\rho$. The line bounds
**all** feasible ratios after dividing by $y\ge\rho$. For the
upper bound, mixing in $O_\rho(r+1/E)$ probability of full search
covers rounding or any small delivery shortfall. Mixing with
waiting corrects excess for an exact target. This uses a single
coin before traffic. The estimates hold uniformly on closed
subintervals of $(0,q)$. No claim of finite feasibility at $q$
is required.

## Two consequences

* The same lower bound at $u=c$ applies whenever $y=q+o(1)$.
  Full search achieves this endpoint. The recency policy of the
  [delivery proof](queue-epochs.md) may always switch on all-full
  without losing delivery optimality in the range proved there.
  Every lane then retries regardless of the command. The next
  mask is either still empty or an exchangeable redraw, and
  renaming lanes makes the continuation values equal. Staying
  would only add a rejection. In particular maximizing delivery
  need not minimize the pooled price.
* For $c\to\infty$ the marginal price above $1/2$ tends to
  $\lambda_\infty=2297/1815$. The optimal ratio tends to
  $3+(\lambda_\infty-1)\max(0,1-1/(2\rho))$. Equating this to
  the [bounded-delay held optimum](held-rate.md) $38999/12896$
  gives the exact dividing floor $3107936/5651407$, about
  $0.54994022$. The queue policy is cheaper **below** that
  fraction. At higher fixed floors below $q$ the held policy is
  cheaper. Equality of limits does not order finite experiments.

This is an analytic proof. Lean checks the probe algebra and the
local switching arguments linked above. The [search calculator](../../scripts/experiments/queue_rate.py) checks the
formulas and numerical evaluations. The uniform approximation and
the probabilistic summation are paper arguments.

## Connected nodes

- Uses [One crossing at every horizon of at least two epochs](segments.md)
- Uses [When remembering the last exit test is optimal](queue-epochs.md)
- Uses [One supporting line certifies a delivery floor](../sea/rate-dual.md)
- Uses [What the next queue test does to a price bound](../sea/price-probe.md)
- Uses [Charging a skipped test at the next return](../hybrid/pair-price.md)
- Uses [The least pooled cost of a held route at a delivery floor](held-rate.md)
- Enables [A single price crossing below a critical delivery fraction](price-cross.md)
- Enables [A free idle in place creates two more optimal search policies](../hybrid/idle.md)
- Enables [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Enables [One spare relay gives simultaneous improvements at large report ages](joint-graph.md)
- [Research index](../../INDEX.md)
