---
id: "proof-slow-short"
title: "Why a third report of age two already moves the crossing"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-slow-limit", "proof-rare-held", "proof-segments"]
enables: ["causeway-rate"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/SlowLimit.lean", "theorems": ["Routing.SlowLimit.partialResponse", "Routing.SlowLimit.stable", "Routing.SlowLimit.deadTable", "Routing.SlowLimit.adjacent", "Routing.SlowLimit.overlap"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/slow_short.py", "command": "python scripts/experiments/slow_short.py", "last_exit_code": 0}]}
extension_hooks: ["H61"]
---

# Why a third report of age two already moves the crossing

With A and B reporting at age one, **all third ages**
$2\le d_E=o(E)$ yield the same limiting scaled crossing,
$$
 0.172200759703 < \lim_{E\to\infty}E(1-p_E) < 0.172200759704.
$$
This includes fixed age two, any larger fixed age, and arbitrarily
slow divergence. The age-one limit is above $0.185318$. Together
with the [proportional-delay calculation](slow-limit.md) this
determines the limit for every convergent ratio $d_E/E$ provided
$d_E\ge2$ eventually. It also handles oscillating ages by taking
subsequences. In particular alternating one and two can destroy
convergence.

By [monotonicity](segments.md), it suffices to get the same limiting
centered held cost for age two and age $\lceil\sqrt E\rceil$. Then
sandwich any $d_E$ in the stated range between two and
$d_E+\lceil\sqrt E\rceil$. Work at $r=1-p=c/E$, $0<c\le5/23$.
We prove a lower bound at age two by the
[short-block comparison](rare-held.md) and identify it with the
attained cost for diverging sublinear delays.

## Response to an isolated redraw

Take the same 28 settled states as in that comparison. For nonempty
live mask $z$ use $(z,q,i)$ where $q$ is the occupied set disjoint
from $z$ and $i\in z$ is installed. Use $D$ for a dead mask with all
queues full. Order the relays A, B, C. On a frozen nonempty mask
retain a live installation or use the first live lane. On a dead
mask fill all vacancies and wait on C.

On a redraw keep the installed choice for the blind epoch, using C
in $D$. At the next decision only the new fast pair is reported.
If it agrees with the old pair, repeat. If it differs, retain the
blind choice when in the new pair, choose another live fast lane
if available, and otherwise use C. At the next decision the entire
new mask is known. Settle as on a frozen mask.

Write $g$ for the column of expected centered redraw costs multiplied
by 32 and $P$ for the settled transition matrix multiplied by 32.
Put $k=|q|$ and $w_z=1$ for the full mask, 5 for other nonempty
masks. The rows have the following charges.

| Old state | $g$ |
|---|---:|
| A or B installed live | $42+k$ |
| Only C live | $53+k$ |
| C and some fast lane live, C installed | $68+k-w_z$ |
| $D$ | 87 |

A live fast installation costs three on a failed choice in a
nonempty mask of mass $15/32$. A dead draw saves $3-k$. With only
C live the blind epoch has numerator 29, every new nonempty pair
requires a switch of total weight 26, and a dead draw saves a
further $2-k$. When C and a fast lane both worked, an unchanged
pair can hide a failure of C for one extra epoch, adding $3\cdot5$.
Repeating the old mask also avoids a switch of weight $w_z$.

For $D$ allow any two commands $X,Y$ along the no-change history.
Only $X$ is blind when the fast pair changes. Starting in $D$,
every failed lane is full after settlement, and when both fast lanes work it does
not matter which is installed by symmetry. The destination law
up to interchange of A and B is therefore the same for all words.
The charges $a(X,Y)$ are

| $X$ | $Y$ fast | $Y=$ C |
|---|---:|---:|
| Fast | 91 | 76 |
| C | 107 | 87 |

A full blind target gives numerator 61. When the new pair is
nonempty a switch adds 26 from C or 10 from a fast lane. On the
mask with only C working, a second fast command adds three losses
and a return to C. A second command to C adds one switch only if
$X$ was fast. Consequently, with $h(X)=11\mathbf1_{X\ne C}$,
$$
 a(X,Y)-87\ge h(Y)-h(X).
$$
Consecutive possible redraw dates overlap by one command. Their
total possible improvement over waiting on C is at most 11 in
these units.

## Why the lower bound holds against every policy

For expected remaining redraw count $t$ define
$$
 V(0)=0,\qquad V'=(g+PV)/32-V .
$$
Since $42\le g\le87$ and $P/32$ is stochastic, Poisson averaging
gives $\operatorname{span}V(t)\le45t/32<1$ throughout $[0,5/23]$.
The continuation is invariant under interchanging A and B. The
response respects this symmetry except for a tie when both fast
lanes work, where both queues clear and the two destinations are
mirror images. For the same $z,q$ allowing both a fast installation
and C, the difference $U=V_C-V_{\rm fast}$ satisfies
$$
 U(0)=0,\qquad U'+U\ge (21-45t)/32>0
$$
by the two charges in the table. Thus the first live lane is a
continuation minimizer whenever a switch is needed.

After a changed pair arrives, every alternative to the prescribed
response either ties up to symmetry or costs at least one extra
offer in conditional mean through settlement. When the pair is
empty, C is live with probability $5/6$ and a fast trial then
adds at least two losses. A dead mask has the same storage charge
after settlement. For a nonempty pair a reported live incumbent
costs zero, while leaving it costs at least one. Without such an
incumbent, a live fast switch costs one. A failed fast target costs
at least two plus a switch. Trying C costs at least three on the
event C is down, which has probability at least $1/2$. If C was
installed and is kept, failure costs four including settlement.
If C was not installed, success still costs one for the switch to C.
Hence even this alternative costs at least two in conditional mean.
The strict comparisons survive the span bound. With an unchanged
pair the second command is fixed by the no-change history.

For clarity, extend $V$ at a block boundary to a charge $\Phi_t$.
On a dead mask take $|q|-3+V_D(t)$. Otherwise charge one if the
installation fails, then take $V$ at the frozen settlement, retaining
a live installation. On a stretch of three or more copied epochs
the frozen rule minimizes loss plus terminal charge. Any additional
loss exceeds the span, while a choice between live lanes reached
at the same cost is resolved by the preceding order. With zero
terminal charge and $t=0$ the same minimum holds. From partly full
dead queues compare to full queues using identical commands. Each
initial discrepancy pays for at most one extra rejection in the
full system, which erases that discrepancy. Any remaining discrepancy
covers the difference in terminal charges by the dead formula or
the span bound. Thus starting with vacancies reduces the full
lower bound by at most $3-|q|$.

Partition traffic into $\lfloor\sqrt E\rfloor$ nearly equal blocks.
In a block of length $l$ put $a=lr$ and $t$ equal to $r$ times
the number of later epochs. Conditional on the past and seed, the
no-change commands are fixed. No redraw and one interior redraw
have respective probabilities $1-a+O(a^2)$ and $a+O(a^2+r)$.
Require three epochs before the redraw and six from it onward.
The remaining schedules contribute at worst $-O(a^2+r)$ by
storage on each constant stretch and bounded terminal charges.

On a nonempty starting mask, a no-change word with an extra loss
already has slack at least $1-45t/32$ on the dominant event. Otherwise
it settles immediately and stays on some live lane. On one interior
redraw the partial response bound applies to that settled state.
On a dead mask the overlapping-word inequality loses only $O(r)$
after summing over equally likely interior dates. These estimates
give, for settled state $s$ and frozen setup or storage charge $b$,
$$
 b+(1-a)V_s(t)+a(g+PV)_s(t)/32-O(a^2+r)
 =b+V_s(t+a)-O(a^2+r)
 \ge\Phi_{t+a}-O(a^2+r).
$$
This bounds expected block loss plus the terminal $\Phi_t$ from
below, using zero terminal charge in the last block. Summation
cancels intermediate charges with total error $O(E^{-1/2})$.
Initially the resulting bound is $(12+\alpha V(c))/32+o(1)$,
where $\alpha$ gives each nonempty mask its weight on the first
live lane with empty queues and gives $D$ weight one.

## Identifying the bound without solving another system

Now take $d_E=\lceil\sqrt E\rceil$ and the attaining policy of
the [slow-report calculation](slow-limit.md). Except on an event
of probability $o(1)$, monitoring has no change, traffic redraws
are separated by at least $3d_E+10$ epochs and the endpoints are
equally clear. This follows by a union bound. Compare the two
responses on this schedule.

* Starting in the first live installation, the prescribed response
  never settles on C when a fast lane works. This remains true at
  every subsequent redraw. With an unchanged pair the blind choice
  therefore suffices until the mask is known. With a changed pair
  the two policies make the same fast decision or both choose C.
* On a dead draw both fill the remaining queues and settle on C.
  The longer delay can postpone the extra admissions until the
  first high report. The waiting test binds with at least $d_E$
  epochs left, so all vacancies fill before the next flag. Their
  timing does not affect the centered charge on a dead stretch.

Thus they have identical costs and settled states on these schedules.
Both costs are bounded by a constant times one plus the number of
flags on all schedules, so the exceptional contribution vanishes.
Poisson averaging the isolated responses gives exactly
$(12+\alpha V(c))/32$. The lower bound at age two matches the
upper bound at the diverging sublinear delay. Monotonicity, finite
uniqueness and the strict signs around the sublinear zero finish
the proof.

[SlowLimit.lean](../../lean/Sea/SlowLimit.lean) verifies the
conditional cost comparisons, the live and dead charges, and the
overlap inequality for every word length. These results start
from three-slot holds, with 12 added to the centered settled cost
on a dead draw to avoid signed subtraction.

[slow_short.py](../../scripts/experiments/slow_short.py) checks the
28 settled states and nine dead words by slot replay. Among 324
conditional response comparisons, 119 have identical cost and
destination up to fast-lane symmetry. The other 205 cost at least
one more in conditional mean before continuation.

## Connected nodes

- Uses [A limiting crossing with two fast reports and one slow report](slow-limit.md)
- Uses [An optimal response to isolated redraws at ages one, two and three](rare-held.md)
- Uses [One crossing at every horizon of at least two epochs](segments.md)
- Enables [The price of a delivery guarantee](../../causeways/rate.md)
- [Research index](../../INDEX.md)
