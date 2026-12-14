---
id: "sea-price-probe"
title: "What the next queue test does to a price bound"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-three", "sea-epoch"]
enables: ["friction-rate", "hybrid-pair-price", "proof-queue-rate", "hybrid-idle", "oracle-rate-audit"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/RateProbe.lean", "theorems": ["Routing.RateProbe.conditional_weights", "Routing.RateProbe.martingale", "Routing.RateProbe.fresh", "Routing.RateProbe.slot_tests", "Routing.RateProbe.fresh_slot", "Routing.RateProbe.increments", "Routing.RateProbe.gaps", "Routing.RateProbe.residuals"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["H57"]
---

# What the next queue test does to a price bound

**Testing one more exit after only failures preserves a conditional
average.** On a redraw two or three simultaneous tests give a different
average. Keeping those cases separate matters because residents retry
even when the sender changes route.

Use the [three-lane law](three.md). Empty and full live sets have
weight one and each other live set has weight five, for total weight
32. Work between two successive independent draws, counting a redraw
that repeats the old mask as a new draw. The analysis may condition on
draw dates. The sender still sees only queues and its own actions.

## Testing one new exit

Fix a time argument. Let $v_k$ be a continuation value with $k$
failed residents and at least one live exit observed under the present
mask. Use $v_3$ for three failures. Let $U_k$ be the average obtained
by continuing to test untried exits until the first success or the
third failure, starting with $k$ failures and no success. Each value
is evaluated at the **same** time argument. Set
$$
 U_3=v_3,\quad 6U_2=5v_2+v_3,\quad
 16U_1=10v_1+5v_2+v_3,\quad
 32U_0=16v_0+10v_1+5v_2+v_3.
$$

Condition on the private seed and the history before the draw. On a
sequence of failures the choices and observations are the same for
every mask blocking the tested set. Repeated tests of those residents
give no further restrictions. The next untried exit therefore has the
following unnormalized conditional weights, regardless of its label.

| Failures $k$ | Live, value $v_k$ | Blocked, value $U_{k+1}$ | Total |
|---:|---:|---:|---:|
| 0 | 16 | 16 | 32 |
| 1 | 10 | 6 | 16 |
| 2 | 5 | 1 | 6 |

In each row the weighted mean is precisely $U_k$. Until a live exit is
seen, the potential stopped at a first success or at three failures is
a martingale in the number of new tests. This identity does not charge
the elapsed time or the trials themselves.

## Several tests on the first slot of a draw

Let $q$ be the occupied set before the offer. The [slot update](epoch.md)
tests all of $q$ and one additional lane exactly when staying on an
empty installed lane. Write $L$ for the size of this tested set.
If all tests fail, use $U_L$. Otherwise use $v_k$ for the number $k$
still occupied after service. Averaging over the new mask gives the
following rows.

| $L$ | Weighted sum | Average |
|---:|---|---|
| 0 | $32U_0$ | $U_0$ |
| 1 | $16v_0+16U_1$ | $U_0$ |
| 2 | $6v_0+20v_1+6U_2$ | $M_1v$ |
| 3 | $v_0+15v_1+15v_2+v_3$ | $M_2v$ |

For example two tested lanes both work with weight $1+5=6$, exactly
one works with weight $4\cdot5=20$ and neither works with weight six.
Thus $32M_1v=6v_0+20v_1+5v_2+v_3$. Put
$D_1=M_1v-U_0$ and $D_2=M_2v-M_1v$. Subtraction gives
$$
 32D_1=10(v_1-v_0),\qquad
 32D_2=5(v_1-v_0)+10(v_2-v_1).
$$
Only the price differences matter to these two increments.

## Identities for a time-dependent price

Suppose the four differentiable values satisfy
$$
 v'+v=(-\lambda+U_0,\ 1-\lambda+M_1v,\
          2-\lambda+M_2v,\ 3+M_2v).
$$
Here $\lambda$ prices a delivery in excess of its two successful hops.
The derivative is with respect to scaled remaining time. With
$x=v_1-v_0$, $y=v_2-v_1$, $z=v_3-v_2$, successive differences give
$$
 32x'=32-22x,\qquad 32y'=32+5x-22y,\qquad z'=1+\lambda-z.
$$
The averages have constant weights, so the same weights applied to
$v'$ give $U'$. The weighted sum of the four equations with weights
$(16,10,5,1)$ gives $32(U_0'+U_0)$. Subtract $32U_0$ and use the
increments. Applying the last three weights and the last two weights
separately gives the other two identities.
$$
 \begin{aligned}
 32U_0'&=23-31\lambda+16D_1+6D_2,\\
 1+U_0-U_1-U_1'&=1-\lambda-2U_0',\\
 6(2+M_1v-U_2-U_2')&=5\lambda-1-6D_2 .
 \end{aligned}
$$
These equalities isolate the terms to bound when a sender postpones
probing after one or two failures. Their signs depend on the price
and time interval.

## Checks

[RateProbe.lean](../../lean/Sea/RateProbe.lean) enumerates the
conditional masses for every tested subset and eligible next lane.
It proves the martingale identity, sums all eight fresh masks for
each subset, and derives the number of tests and the resulting
potential directly from the packet update in `slot_tests` and
`fresh_slot`. Theorems `increments`, `gaps` and `residuals`
verify the displayed linear identities for signed integer numerators
on a common scale. One unit has numerator $H$ and the price has
numerator $L$ in the slope lemmas. The same identities over the reals
follow by linearity. The differential equations are hypotheses for
these algebraic checks. A limiting policy comparison also requires
controlling elapsed time and proving the required signs.

## Connected nodes

- Uses [How much a held controller loses when a mask is redrawn](three.md)
- Uses [What one held relay command costs](epoch.md)
- Enables [Can one lost admission pay for a skipped test?](../friction/rate.md)
- Enables [Charging a skipped test at the next return](../hybrid/pair-price.md)
- Enables [The optimal queue sender has three operating regimes](../proofs/queue-rate.md)
- Enables [A free idle in place creates two more optimal search policies](../hybrid/idle.md)
- Enables [Replaying the delivery-floor and graph results](../oracles/rate-audit.md)
- [Research index](../../INDEX.md)
