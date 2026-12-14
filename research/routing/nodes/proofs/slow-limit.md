---
id: "proof-slow-limit"
title: "A limiting crossing with two fast reports and one slow report"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-equal", "proof-slow", "proof-segments", "proof-visibility"]
enables: ["proof-slow-short", "proof-aged-graph"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/SlowLimit.lean", "theorems": ["Routing.SlowLimit.dated", "Routing.SlowLimit.ordinary", "Routing.SlowLimit.startup"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/slow_limit.py", "command": "python scripts/experiments/slow_limit.py", "last_exit_code": 0}]}
extension_hooks: ["H61"]
---

# A limiting crossing with two fast reports and one slow report

Give A and B age one and C age $d_E$, in the
[three-relay experiment](segments.md) with A installed. Write $p_E$ for
the crossing of optimal expected drops. If $d_E\to\infty$ and
$d_E/E\to\gamma\in[0,\infty]$, then
$$
 E(1-p_E)\longrightarrow c_\gamma .
$$
The case $\gamma=0$ here means a **diverging sublinear age**. It
gives a different answer from age one. Each row gives strict endpoints
$h/10^{12}$ and $(h+1)/10^{12}$.

| C report | $h$ | Approximate crossing |
|---|---:|---:|
| [Age one](equal.md) | 185318324673 | 0.185318 |
| Diverging, $o(E)$ | 172200759703 | 0.172201 |
| $\lceil E/2\rceil$ | 166729712791 | 0.166730 |
| $E$ | 161790434663 | 0.161790 |
| $2E$ | 150819958197 | 0.150820 |
| $d_E/E\to\infty$, or C never reports | 99667233602 | 0.099667 |

The function is continuous on this extended range of $\gamma$. It
decreases strictly until $\gamma=(16/3)\log(5/3)/c_\infty$, then
stays at $c_\infty$. This gives a test for every fixed fraction of
the horizon without extrapolating finite crossings.

Two decisions account for the change. When A or B recovers after a
period on C, the sender switches to the fast pair even if C happens
to work. A sufficiently old report leaves a real risk of wasting many
offers on C. When both fast lanes fail, the sender uses C but can
sometimes save drops by filling extra fast buffers. A return to C
costs an extra setup in the middle of traffic. Near the end it can
pay to wait and fill the buffers with the last commands.

## The reported state and the policy

Set $r=1-p=c/E$, with $0<c\le5/23$, and write
$$
 u=c/32,\qquad v=u/E,\qquad q=1-26v,\qquad n=d_E-1.
$$
At decision $j$ write $V_j$ for the working subset of A and B at
$j-1$, and $W_j$ for the indicator of an all-dead mask at $j-1$.
Given $V_j=\varnothing$, call the report **high** if the mask at
$j-d_E$ was dead and the pair has stayed empty through $j-1$. Call
it **low** if the pair has stayed empty over that same window and C
was live at its start. Otherwise the most recent empty period has
yet to reach the delayed report.

As in the [monitoring calculation](slow.md), the conditional mean of
$W_j$ is
$$
 x_j=\begin{cases}
 1/6+(5/6)(p/q)^n & \text{high},\\
 (1-(p/q)^n)/6 & \text{low},\\
 1/6 & \text{otherwise}.
 \end{cases}
$$
A change in the fast pair certifies a redraw. A further step preserving
the empty pair has conditional copy probability $p/q$. These facts
also apply at startup. With no C reports use $1/6$ throughout.
Write $b_E=5(1-(p/q)^n)/6$ and $s_E=(1-3b_E)_+$. Their limits are
$$
 b=\tfrac56(1-e^{-6u\gamma}),\qquad s=(1-3b)_+ .
$$

Here is a policy attaining the limit. Use the installed fast lane
when reported live, another live fast lane if available, otherwise
C. Replay the two fast queues from the commands and dated fast bits.
On a high report let $k$ be the number of vacant fast queues. If
$ks_E>0$, fill both vacancies or the sole vacancy in these cases.

* At the start, put the fast visits before the first use of C.
* In the interior with $a$ more epochs after the present one, fill
  when
  $$
     ks_E-b_E\ \ge\ ks_E(q^a+5p^a)/6.
  $$
  Use consecutive commands, then return to C.
* At the end, reserve the last $k$ commands for the visits if the
  high report still holds. Decide this last block at the penultimate
  epoch, including when $k=1$.

Use the ordinary rule between blocks. A block in progress can take
precedence over a new decision. At finite $E$ this terminal rule takes
priority over an interior block starting in the last two epochs. The proof
below bounds the cost of collisions. No belief about the queue at C
is needed for decisions. Its occupancy does enter the expected loss.

Keeping just the latest complete mask and the latest pair would
confuse a high report with a return to the empty pair after an
intervening change. With $0<\gamma<\infty$ and $s>0$ both cases
have positive limiting probability at startup. In the first, using
C immediately gives up the free first block. Its later value is
strictly below $2s$, by the waiting formula below. In the second,
a fast visit has strictly negative expected gain. A flag recording
whether the pair has changed within the window resolves this
ambiguity. The age of the current empty period, capped at $n$,
suffices to update it.

## Cost before the extra visits

Subtract three losses per dead traffic epoch. Start by using the
ordinary rule alone. Its initial mean residual is $14/32$. We can
price a redraw by its blind epoch and the subsequent response on a
copy. Write $w_i$ for the probability of C occupied and the fast
pair nonempty after settling through $i$ redraws. Then
$$
 w_0=0,\qquad w_{i+1}=\tfrac{15}{32}(w_i+6/32).
$$
On leaving an empty pair the blind command still uses C. Thus even
a previously empty C queue fills if C fails on the new mask. When a
fast lane was being used, only an existing resident can remain.
Both cases require a nonempty new pair and C bad, of mass $15/32$.

The following charges have denominator 32. They use the
[epoch costs](segments.md), including the change in storage on a
dead mask.

| Old pair | Blind epoch | Response | Sum |
|---|---:|---:|---:|
| Nonempty, C occupancy $z$ | 29 | $10+5-(1-z)$ | $43+z$ |
| Empty, old dead indicator $W$ | $29+32W$ | 26 | $55+32W$ |

A blind stay costs two on a nonempty mask with the chosen exit bad,
of mass $15/32$, and saves one if all fail. Add one if the installed
queue was full. For a fast choice the next switch is required on a
new pair containing only the other lane or when only C works. A new
dead mask also admits at C if vacant. With C installed a nonempty
pair requires the switch. The stationary weights for the rows are
$26/32$ and $6/32$, with dead probability $1/32$. The resulting
mean per redraw is $(185/4+w_i)/32$.

The redraw count tends to Poisson with mean $c$. Given a fixed
count, the scaled dates converge to the order statistics of
independent uniform points. With $i$ counting the redraws through
scaled time $t$, the expected value of $w_i$ tends to
$90(1-e^{-17ut})/(32\cdot17)$. Integrating the redraw charges gives
the limiting ordinary cost $B(c)$ in centered units,
$$
 32B(c)=14+\tfrac{185}{4}c+\tfrac{90c}{32\cdot17}
             -\tfrac{90}{17^2}(1-e^{-17u}).
$$
A redraw on the first or last epoch or a consecutive pair of flags
has probability $O(1/E)$. On any schedule with $N$ traffic flags the
ordinary residual and the sum of the separated charges are bounded
in absolute value by a constant times $N+1$. The counts have bounded
second moments, so those exceptions have vanishing cost.

## Why arbitrary held policies reduce to fast vacancies

We prove a reduction up to $o(1)$ in expected loss. This step allows
changing policies with $E$. In the following auxiliary problem a
vacancy belongs to a **down** fast lane. Initially every down fast
lane has one. It expires when that lane works. At each transition a
newly down fast lane has a vacancy unless it was the live fast choice
just made, which fills it automatically. If both worked, either live
choice can be used for this update. The distributions of future
opportunities agree by symmetry. Vacancies of a lane that stays down
persist until used.

Only at a high report may the sender use vacancies. Each earns $s_E$
and disappears. A nonempty group used at one date pays $b_E$ once,
except at the first and last dates where it is free. With no C
reports the optimum gain is zero. Denote the maximum expected gain
by $G_E$. We claim that the centered held optimum is
$$
 B(c)-G_E+o(1).
$$

**Few exceptional commands.** Call a choice exceptional if it is
outside a nonempty reported pair, or fast when the pair is empty.
For the first case a choice of C can fail, for the second C can be
the only working lane. The conditional chance of a nonempty mask at
$j-1$ on which the choice fails is at least
$\delta_E=(1-(p/q)^n)/6$. Indeed every pair has stationary mass at
least $6/32$, and the less likely conditional value of C has
probability at least $1/6$ after a redraw preserving that pair. A
known change only improves the bound. Without C reports take
$\delta_E=1/6$.

On a copy each such failure costs at least two. Dead intervals save
at most $3(N+1)$ in total by storage. Comparing with the ordinary
policy bounds the expected exceptional count by $O(1/\delta_E)=o(E)$,
since $d_E\to\infty$. A voluntary change between two reported live
fast lanes costs one on a copy and has bounded expected count.
These are estimates for an optimum, which suffices for a lower bound.

Choose integers $m=o(E)$ tending to infinity faster than the expected
exceptional count. With probability tending to one, all of the
following hold.

1. There is no flag at epoch zero, on the final $m$ epochs, or next
   to another traffic flag.
2. At a flag the current and preceding commands are ordinary, with
   no voluntary fast change on the flag.
3. At least one of the final $m$ commands is ordinary.

For item 2 use independence of the current innovation from the two
commands and their reported states. Item 3 follows by Markov's
inequality. In particular a flag always finds a stay on a live fast
lane of the old mask, or a stay on C after an empty pair.

**Accounting for the choices.** Before each innovation define a
reference choice. Use C on an empty pair. On a nonempty pair use
the actual command if in the pair and otherwise a live fast lane.
Include the ordinary startup charge once.
On each redraw charge the blind stay on that choice followed by
the ordinary response, using the actual fresh mask before averaging. Track C in the reference by the settling rule above.
The fresh mask is independent of the choice and the table has the
same conditional mean for either fast choice. Thus the reference
has expectation $B(c)+o(1)$.

Consider the constant stretches between blind epochs. On a nonempty
fast pair an ordinary fast command occurs by the end of each stretch.
Reaching it costs at least the reference setup if the incoming route
was outside the pair. Other visits cannot reduce this cost. At the
next blind epoch actual occupancy at C dominates the reference
occupancy. An extra use on a down C can only fill it, and when the
pair was empty the last ordinary use makes the occupancies agree.
Thus actual dead admissions at C are bounded above by the reference
allowance, including the initial admission.

On an empty pair put $F_j=1$ if the command targets a vacant fast
queue and zero otherwise. Also put $F_j=0$ on a nonempty pair.
This is known before the current innovation by replaying fast bits.
On a copy each such command fills its target. Write $H_j$ for the high
indicator. Group consecutive fast commands made on the empty pair.
Let $D_j=1$ only at the first $H_jF_j=1$ in each such group, excluding
date zero and the final $m$ dates. In particular if the first such
fill was at zero there is no charge later in that group.

On the good event the saving against the reference is at most
$$
 \sum_j\left[ H_j F_j(3W_j-2)+(1-H_j)F_j(2W_j-1)
                    - D_j(1-W_j)\right].
$$
To check this, blind epochs have no fast fill on a reported empty
pair. In a copied dead stretch each extra admission saves one. When
only C works a vacant fast visit costs two, and returning to C costs
one per returning group. Each charged group returns, by the conditions
at the next flag and at the terminal block. The first return might
already be counted in the reference setup when the incoming lane is
fast. If that first group is charged it must have started with a
non-high visit. Indeed a transition from a working pair precludes
a high report, and a high first fill at date zero is exempt. A
non-high vacant visit was charged just one of its two losses above.
A full visit costs three and was charged zero. Either leaves room
for the setup already counted. This proves the inequality even when
a group spans a change in the delayed reports.

The number of first fills is at most $2(N+1)$. The displayed sum
and the reference charges are therefore $O(N+1)$ on all paths. On
the exceptional event the actual centered cost is still bounded
below by $-3(N+1)$. Cauchy–Schwarz now permits taking expectations
of the displayed sum **without conditioning on good paths**. The
conditional mean of $W_j$ is $x_j$ on an empty pair. A non-high
fill contributes at most $-2/3$ in expectation. Dropping those terms
and taking the positive part for high fills gives the upper bound
$$
 \mathbb E\sum_j(s_E H_j F_j-b_E D_j)+o(1).
$$

**Comparison with the auxiliary choices.** Simulate these commands
from their reports. At a high fill use all still available auxiliary
vacancies, if any. On good paths each actual high fill belongs to a
distinct vacancy, either available now or already used in the
simulation. Extra visits can destroy an opportunity but cannot
create one. No vacancies are born inside a consecutive group on an
empty pair. Thus each paid auxiliary use is covered by a group
charge if free uses are allowed on all final $m$ dates. Counts on
discarded paths are again $O(N+1)$. This simulation needs no advance
knowledge of flags. In the last $m$ dates the pair and high indicator
are constant except with probability $O(mr)$. A change requires
a flag at the new fast date or the new delayed date. Otherwise a
window gaining or losing its oldest bit cannot change high status. On constant histories the final uses can
all wait until the very end. Replacing those uses by spending every
available vacancy at the last high decision if the last date is high
therefore costs $o(1)$. This proves the lower bound for held loss.

**Attainment.** It suffices to use every available vacancy together
when acting. A leftover vacancy can earn at most $s_E$ in all its
future uses and costs nothing extra to include now. A block of $k$
fast visits on a copied empty pair earns one per new admission on a
dead mask, costs two per visit if C works and incurs one extra return
if C works and the block is interior. This realizes the conditional
reward $ks_E-b_E$ whenever $s_E>0$, with no return premium at the
endpoints. At startup the switch to C was already budgeted. A high
interior decision requires that the preceding pair was empty for
large $E$, so the previous ordinary route is C. No new vacancy can
become available before a change of pair.

Simulate the auxiliary decisions with the ordinary choices between
blocks. The final decision may be moved to the penultimate date as
described above by the same constant-history argument. There are at
most $2(N+1)$ visits. A flag during any proposed block or its return
has probability $O(r)$ in total by conditioning at each start and
summing the expected number of starts. Changes of the relevant
reports in the last two epochs also have probability $O(r)$. Away
from these exceptions and the endpoint and spacing exceptions, the
packet accounting is exact. Here the pathwise reward assigned to a
visit starting at $j$ is $k(3W_j-2)$ less $1-W_j$ for an interior
block. Sum these proxies on **all** histories before taking their
conditional means given the reports at the chosen dates. Conditioning
on the absence of exceptions could change those means. On every path both the residual and the
sum of proposed rewards are $O(N+1)$, since each override affects
only a bounded number of commands or returns. The exceptional cost
vanishes. This proves the reduction.

## Waiting, including a return to the empty pair

For the rest of the calculation abbreviate $b_E,s_E$ by $b',s'$.
Use $a$ for the number of further decisions after the current one.
Track the value belonging to the present vacancies alone. New
vacancies will be added separately. A birth after startup can only
occur from two working fast lanes, when the unselected one fails.
Both were clear, so a new vacancy never joins a surviving one.

Let $P(a)$ be the value of one vacancy when the other fast lane
works. With $k=1,2$ vacancies and an empty pair write $H_k(a)$ and
$L_k(a)$ for the values on high and low reports, ignoring the free
startup privilege. If the first report from this empty period is
still $l$ steps away the value is
$$
 F_k(l,a)=\mathbf1_{l\le a} q^l
      \frac{H_k(a-l)+5L_k(a-l)}6
    +10kv\sum_{i=0}^{\min(l,a)-1}q^i P(a-i-1).
$$
At that first report the conditional probability of a dead mask at
entry is $1/6$. If the pair changes sooner, a singleton working pair
can preserve one vacancy with mass $10k/32$ on a redraw. No other
change preserves a vacancy.

At zero remaining steps $P=L_k=0$ and $H_k=ks'$. For one further
step use
$$
\begin{aligned}
 P(a+1)&=(1-22v)P(a)+6v F_1(n,a),\\
 H_k(a+1)&=\max\{ks'-b', (1-31v)H_k(a)+5vL_k(a)+10kvP(a)\},\\
 L_k(a+1)&=vH_k(a)+(1-27v)L_k(a)+10kvP(a).
\end{aligned}
$$
For example, if the pair stays empty one more step, the next
delayed C bit follows the old conditional kernel inside the empty
pair. Multiplying its conditional weights by $q$ gives $1-31v,5v$
from high and $v,1-27v$ from low. This uses the fact that the future
fast pair law is independent of the unreported C given the current
pair. A singleton with a vacancy either stays that singleton, goes
empty or destroys the vacancy.

These equations give the explicit waiting test
$$
 H_k(a)=\max\{ks'-b',\ ks'(q^a+5p^a)/6\}.
$$
Indeed all values lie between zero and $ks'$ for their vacancy
count, and $H_k(a)\ge(1-31v)^a ks'$. The continuation on the high
row is strictly below $H_k(a)$ when $s'>0$, since
$31(1-31v)^a\ge31(1-31c/32)>15$. Once the immediate reward binds
it stays binding. Before the first binding and up through $a=n$,
$P$ is zero and the two-state kernel gives the displayed waiting
value. If $1\le n\le E-1$ then $b'\le5nv/q$, $s'>4/5$ and
$$
 ks'(1-q^n)\ge ks'\frac{26nv}{1+26nv}>5nv/q\ge b'.
$$
Thus binding occurs by $n$. When $n>E-1$ the first kernel already
covers the horizon up to binding. Zero gain is immediate if $s'=0$.

For $T=E-1$, total expected gain satisfies
$$
\begin{aligned}
32G_E={}&20P(T)+q^n(2s'+5L_2(T))\\
 &+156v\sum_{i=0}^{n-1}q^i F_2(n-i,T)
   +6v\sum_{a=0}^{T-1}(10P(a)+6F_1(n,a)).
\end{aligned}
$$
Initially a singleton has mass $20/32$. The stationary empty pair
has mass $6/32$ and backward persistence $q$. Its most recent change
was $i<n$ steps ago with conditional probability $26v q^i$. The
mature high case gets the free initial block. For the last sum, the
probability of a previous double-live pair is $6/32$. A redraw
creates the vacancy with a singleton of weight 10 or an empty pair
of weight 6. These are all births. This also explains why no count
above two is needed and why using a vacant lane now can affect
several later redraws.

## Passing to continuous time

Use $t\in[0,1]$ for remaining time and reuse the letters for the
limits. Write $A_k=(H_k+5L_k)/6$. Then
$$
\begin{aligned}
 H_k(t)&=\max\{ks-b,ks(e^{-26ut}+5e^{-32ut})/6\},\\
 F_k(l,t)&=\mathbf1_{l\le t}e^{-26ul}A_k(t-l)
       +10ku\int_0^{\min(l,t)}e^{-26uy}P(t-y)\,dy,\\
 P'(t)&=u(-22P(t)+6F_1(\gamma,t)),\\
 L_k'(t)&=u(H_k(t)-27L_k(t)+10kP(t)).
\end{aligned}
$$
Start $P,L_k$ at zero and interpret derivatives through the integral
equations at a jump. In particular $P$ vanishes up to time $\gamma$
when $\gamma>0$. For $m_0=\min(\gamma,1)$ the limiting gain is
$$
\begin{aligned}
32G={}&26P(1)+192u\int_0^1P(t)\,dt\\
 &+e^{-26u\gamma}
       \left(2s+5L_2(1)+156u\int_{1-m_0}^1 A_2(t)\,dt\right)\\
 &+120u\int_0^{m_0}(e^{-26uy}-e^{-26u\gamma})P(1-y)\,dy .
\end{aligned}
$$
To obtain this expression first take the Riemann sums in $32G_E$.
In the birth term use $6F_1=P'/u+22P$. In the initial empty-period
term split $F_2$ at maturation and interchange the order of the two
integrals for an earlier singleton. For $\gamma\ge1$ only the
middle line remains. If $\gamma=\infty$ or C never reports, $G=0$.

For justification, the explicit high row converges uniformly on
the time mesh. The other two rows have uniformly bounded values and
increments $O(1/E)$. From any subsequence take uniformly converging
linear interpolants along a further subsequence. In the waiting
formula the single maturity cutoff affects a set of integration
measure zero. Bounded convergence in the summed recurrences gives
exactly the integral equations, including for $\gamma=0$. The
difference of two solutions in running supremum norm is bounded by
a constant times its time integral, directly from the formula for
$F_1$. Hence the solution is unique. The same argument gives
continuity in $c>0$ and finite $\gamma$. At infinite delay the gain
is already zero once $s=0$.

## The zero and its dependence on delay

Use $Q(c)$ from the [common-age queue rows](equal.md). The limiting
gap is
$$
 D_\gamma(c)=B(c)-G-Q(c).
$$
At $c\downarrow0$ this tends to $-5/32$ for each finite $\gamma$
and $-3/32$ for missing or infinitely delayed reports. For
$d_E/E\to\infty$ the value at exactly $c=0$ with finite reports
remains $-5/32$. Convergence at that endpoint is unnecessary.
The [finite comparison](segments.md) and its
[missing-report version](visibility.md) give
$32D_\gamma(c)\ge-5+23c$ and an increase of at least $3(y-x)$ in
$32e^cD_\gamma(c)$ between $0<x<y\le5/23$. The missing-report bounds follow by the same
drift argument, which uses independence from a fresh mask, and by
the normalized comparison with fixed monitoring. Thus the continuous gap has one zero on this interval.
Testing opposite signs and using finite uniqueness gives convergence
of the crossings. If the upper endpoint were a zero the finite upper
bound on $E(1-p_E)$ gives the same conclusion.

Earlier reports can simulate later ones. More strongly, for
$\gamma_1<\gamma_2$ and $s(\gamma_2)>0$, the improvement at fixed
$c>0$ is strict. On an initial high report for the slower system
the slower optimum uses both fast vacancies. Conditional on this
event the faster report finds C live with limiting probability
$5(1-e^{-6u(\gamma_2-\gamma_1)})/6>0$. Here the fast pair stayed
empty throughout. Skip the first block on precisely that event,
continuing to simulate the slower choices and leaving the extra
vacancies unused. The two forfeited visits each had strictly
negative conditional gain using the faster information. The event
has positive limiting mass and the collision errors still vanish.
If only the faster system has $s>0$, its initial blocks alone give
strict improvement over zero gain. As $s=0$ exactly for
$c\gamma\ge(16/3)\log(5/3)$, these comparisons prove the strict
decrease and plateau claimed above. Continuity follows by testing
signs on either side of each zero. The same subsequence argument
gives $E(1-p_E)-c_{d_E/E}\to0$ even for oscillating ratios with
$d_E\to\infty$.

## Reproducible checks

[SlowLimit.lean](../../lean/Sea/SlowLimit.lean) proves that the
ordinary choice uses only the fast pair and derives the startup,
redraw and carried-C rows from three-slot holds. The vacancy
comparison and the continuous limit are proved above.

[slow_limit.py](../../scripts/experiments/slow_limit.py) checks the
ordinary charges and carried occupancy by 208 slot replays. It also
pools full hidden paths into observation trees and tries every
subset of vacancies at each decision. Five finite cases agree
exactly with the auxiliary recurrence. This checks the auxiliary
optimization. Its approximation of the original held problem is
the asymptotic comparison above.

For the strict intervals the script uses outward-rounded integer
arithmetic. It splits the high row at its threshold by bisection.
At $\gamma=0$ use $H_k=k$ and $L_2=2L_1$. At $\gamma\ge1$ use
$P=0$. At $\gamma=1/2$ integrate the first half with $P=0$. In
the second half drive $P(t)$ by the first half's
$A_1(t-1/2)$ and by $Z(t)=\int_{1/2}^t e^{-26u(t-y)}P(y)\,dy$,
which satisfies $Z'=P-26uZ$. Between threshold dates these systems
are linear after adjoining a constant and the two exponentials.
For matrix norm at most 2 and initial norm at most 4 the Taylor tail
after degree 28 is below $8\cdot2^{29}/29!$. The queue sum through
18 redraws uses the geometric bound from the linear charge majorant
$17+46j$ in units of $1/32$. The endpoints in the table have
opposite certified signs.

## Connected nodes

- Uses [Four occupancy counts when all report ages agree](equal.md)
- Uses [An old third report can move the limiting crossing](slow.md)
- Uses [One crossing at every horizon of at least two epochs](segments.md)
- Uses [Which reports are enough to reverse the ranking?](visibility.md)
- Enables [Why a third report of age two already moves the crossing](slow-short.md)
- Enables [A graph scaling law for stale reports](aged-graph.md)
- [Research index](../../INDEX.md)
