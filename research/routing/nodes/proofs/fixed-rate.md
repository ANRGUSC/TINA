---
id: "proof-fixed-rate"
title: "A higher delivery floor can reverse the winner at fixed persistence"
state: "S4"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-epoch", "proof-queue-epochs", "proof-efficiency", "proof-pooled-floor"]
enables: ["proof-sharp-fixed", "causeway-rate"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/FixedRate.lean", "theorems": ["Routing.FixedRate.quadratic", "Routing.FixedRate.accumulate", "Routing.FixedRate.rows", "Routing.FixedRate.held", "Routing.FixedRate.held_ratio", "Routing.FixedRate.queue_ratio"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/fixed_rate.py", "command": "python scripts/experiments/fixed_rate.py", "last_exit_code": 0}]}
extension_hooks: ["H59"]
---

# A higher delivery floor can reverse the winner at fixed persistence

**At $p=63/64$ and any $E\ge256000$, the queue sender is cheaper at
a delivery floor of $1/2$. The held sender is cheaper at $3/4$ and
$9/10$.** Both classes can meet all three floors. No threshold in
persistence alone can decide the ranking.

Use the [three-relay experiment](../direct/relay-hold.md) with report
ages $(1,2,3)$ and $H=3E$ offers. Write $r=1-p>0$ and $(y,t)$ for
the mean deliveries and attempts including final recovery. Minimize
$t/y$ subject to $y\ge\rho H$. Private coins are allowed.

| Floor | Persistence range | Sufficient horizon | Strictly cheaper |
|---|---|---|---|
| $0<\rho\le1/2$ | $0\le p<1$ | $Er\ge288$ | Queue |
| $3/4$ | $63/64\le p<1$ | $Er\ge4000$ | Held |
| $9/10$ | $39/40\le p<1$ | $Er\ge4000$ | Held |

For each fixed $p<1$ the optimal queue ratio tends to **exactly 3**
at every positive floor through $1/2$. Above $1/2$ the limiting inferior
is strictly larger wherever the floor remains feasible. These claims
also hold along varying probabilities with $Er\to\infty$. The
[one-packet bound](floor.md) is $5/2$ when there is no positive
delivery fraction to maintain.

## Half the offers on one lane

Command A first in every epoch. If its queue is empty after that
slot, use A twice more. Otherwise command B then C. The only two
possible boundary configurations are empty with A installed or a
resident on A with C installed. In the second case returning to A
costs the first offer and the resident still tries its exit.

There is one exit attempt on A every slot and no rejections.
A works in half the slots on average, and a terminal resident has
probability $1/2$. The [ledger](../sea/epoch.md) gives
$$
 y=(H+1)/2,\qquad t=3H/2+1,\qquad t/y=3-1/(H+1).
$$
Always holding A also makes the first floor feasible.

## A lower bound for every held program

Give the controller all past masks and queues. Write $N$ and $N'$
for the numbers of residents before and after an epoch and $z$ for
the previous mask. Use admissions for $Y$ and $2Y+J+F$ for $T$, where
$J$ counts rejections and $F$ counts failed exits. This prepays the
last successful hop while retaining all retries. For each command,
conditional on the past,
$$
 r\,\mathbb E(T-3Y)+(6-4r)\mathbb E(N'-N)
 \ge 2pr\,\mathbf1_{z=0}+r^2/2. \tag{1}
$$
Indeed let $c=T-3Y$, $d=N'-N$, with subscripts $C,R$ for copy
and fresh-draw means. The three inequalities are
$$
 d_C\ge0,\qquad c_C+2d_C+6d_R\ge2\mathbf1_{z=0},
 \qquad c_R+2d_R\ge1/2.
$$
They follow by the three-slot updates for all 243 compatible
queue, installation, previous mask and command choices.
Multiply respectively by $6p^2,pr,r^2$ and add. The
[Lean proof](../../lean/Sea/FixedRate.lean) checks the physical
rows and this combination. Stationary monitoring applies also
at the first choice. Summing (1), using $N_0=0$, $N_E\le3$ and
$\Pr(z=0)=1/32$, gives
$$
 t-3y\ge E(1+7r)/16-3(6-4r)/r.
$$
Thus $Er\ge288$ suffices for the first comparison. At any fixed
positive feasible floor the limiting inferior of the held ratio
is at least $3+1/48$ when $Er\to\infty$, since $y\le3E$.

## A queue lower bound from delayed redraw flags

Grant the queue sender one extra observation. After each entire
epoch it learns whether that epoch began with a fresh draw, even
if the mask repeated. **It never learns the current flag before or
during the three decisions.** A dummy previously untested stationary
mask makes the same construction valid at the first epoch.

At a boundary mark each lane as unknown, tested live since the
latest redraw, or full. These are tags 0, 1 and 2. A tested blocked
lane stays full until the next redraw. A tested live lane is empty.
Conditional on all observed history and past flags, the last mask
has the stationary weights restricted to the tested bits. Indeed,
every compatible mask reproduces all observations since that draw.
This is the [queue posterior argument](queue-epochs.md) with the
previous redraw dates revealed. By symmetry put the installed tag
first and sort the other two, leaving 18 states.

For the following triples $(U,\delta,B)$ and $0<r\le1/U$ the
[calculator](../../scripts/experiments/fixed_rate.py) certifies
$$
 t\ge(3+\delta)y-\delta H/2-B/r. \tag{2}
$$

| $U$ | $\delta$ | $B$ |
|---:|---:|---:|
| 1 | 0 | $39/4$ |
| 1 | $59/2378$ | $51681/4756$ |
| 2 | $211/825$ | $9027/550$ |

For the first row, (2) and the one-lane policy squeeze the optimal
ratio to 3. For either positive premium it gives a lower bound
$3+\delta(1-1/(2\rho))-B/(ry)$ at floor $\rho$. The second row
therefore proves that $1/2$ is the largest floor with limiting cost 3.

### Checking all three-slot policies

Set $x=Ur$ and $V=(1-x)A+xZ$ on the 18 states. The script lists
both endpoint vectors as integers over one scale. They vanish
initially and lie in $[0,B]$. For $G=T-(3+\delta)Y+3\delta/2$
check
$$
 r\,\mathbb E G + \mathbb E V(s')-V(s)\ge0.
$$
For each fixed tree this is quadratic in $x$. Write $C,R$ for
expectations under the restricted old mask and a fresh draw,
respectively. With primes denoting terminal values, the required
three coefficients, multiplying the middle one by $U$ and the
last by $U^2$, are
$$
\begin{aligned}
 &C[A']-A,\\
 &C[UZ'+(U-1)A'+G]+R[A']-U(A+Z),\\
 &(U-1)C[UZ'+G]+R[UZ'+G]-U^2Z .
\end{aligned}
$$
Their basis is $(1-x)^2,x(1-x),x^2$. Minimize each coefficient
separately. For a command, test all residents and any new admission.
Partition the weighted hidden outcomes by the resulting queue vector,
optimize the next command separately for each observed vector, then
sum before minimizing the current command. A redraw clears the old
tested-live tags in that hidden branch. The controller cannot use
this reset until the epoch ends. The script checks all 54 minima
per row without optimizing separately for indistinguishable masks.

The [formal algebra](../../lean/Sea/FixedRate.lean) verifies the
quadratic implication, telescoping and conversion to a ratio at the
floor after clearing denominators. The information argument and the
integer minimizations above supply its hypotheses. Accumulation gives
(2) for the stronger controller, hence for every original queue policy.

## A held rule that beats the higher floors' lower bounds

Use only the latest complete mask, dated three epochs earlier. If the
installed lane works there, keep it. If a different live route is
needed, take the first available one. If the report is dead, keep
the installation. The next bounds account for every resident, including
ones the sender no longer selects.

Let $d_j=[1+15(1-p^j)]/32$. The chosen lane is blocked $j$ epochs
after the report date with probability $d_j$. A copy chain of length
$j$ retains the reported status, and a fresh draw makes the lane
fair. After the first command, a change occurs with probability
$\sigma=15r/32$. It requires a new draw on the report date which
excludes the installation but contains another live route. The first
change has probability $15/32$.

Let $m$ be the expected number of residents before a later epoch.
An old resident survives with probability $1-r/2$. When the chosen
lane was live in the preceding epoch it becomes blocked with
probability $r/2$. When it was blocked, a new resident requires
a change since the preceding command would have left the chosen lane
full. Given a change, that lane was live on the report date and
blocked two epochs later with probability $(1-p^2)/2$. Hence
$$
 m'\le(1-r/2)m+(r/2)(1-d_2)+(1-r/2)\sigma(1-p^2)/2
 \le(1-r/2)m+(r/2)(31/32).
$$
The first post-epoch mean is $d_3\le1/2$, so $m'\le31/32$ throughout.
Every failed exit belongs to a terminal resident of that epoch.
Mean failures per epoch are at most $93/32$.

A currently live choice admits three packets except for a possible
change or an initial rejection on an old resident. A blocked lane in
the preceding epoch becomes live with probability $r/2$. Ignoring
admissions on blocked choices gives, with $D=15p/32$,
$$
 L=3(1-d_3)-\sigma-rd_2/2,\qquad
 y\ge EL-D,\qquad t\le y+E(3+93/32-\sigma)-D.
$$
The attempt bound counts actual first hops, admissions and failures.
Here are the exact endpoints using the third row of (2).

| Floor | Largest $r$ | $L/3$ | Held upper ratio as $E\to\infty$ | Queue lower ratio $a$ as $E\to\infty$ |
|---|---:|---:|---:|---:|
| $3/4$ | $1/64$ | $47541173/50331648$ | $146508725/47541173$ | $7636/2475$ |
| $9/10$ | $1/40$ | $457277/491520$ | $1423037/457277$ | $23119/7425$ |

For any price $a>2$ the gap
$g=(a-1)L-3-93/32+\sigma$ decreases as $r$ increases, as seen by
substituting $L$. Thus the smaller redraw rates preserve the upper
ratios too. At the queue lower price the held program satisfies
$t-ay\le-Eg+(a-2)D$, while every feasible queue rule has
$t-ay\ge-B/r$. The script checks $4000g>B+(a-2)15/32$ and
$4000(L-3\rho)>15/32$ at each endpoint. This proves the two finite
comparisons. The queue floor is feasible by the
[recency loss bound](efficiency.md), at most
$[22+(E-1)(3+19r)]/32$ in expectation. No exchange of the fixed-$p$
and frozen limits is used.

## Connected nodes

- Uses [What one held relay command costs](../sea/epoch.md)
- Uses [When remembering the last exit test is optimal](queue-epochs.md)
- Uses [More deliveries with fewer attempts per delivery](efficiency.md)
- Uses [Five halves is sharp only with at most one delivery](floor.md)
- Enables [One unresolved lane gives the sharp queue price above half rate](sharp-fixed.md)
- Enables [The price of a delivery guarantee](../../causeways/rate.md)
- [Research index](../../INDEX.md)
