---
id: "proof-reconfigure"
title: "Is it worth changing routes for a single hold?"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-forecast", "proof-locked"]
enables: ["proof-review"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Reconfigure.lean", "theorems": ["Reconfigure.held_exact", "Reconfigure.cost_exact", "Reconfigure.service_balance", "Reconfigure.stay_optimal", "Reconfigure.switch_optimal", "Reconfigure.switch_strict", "Reconfigure.tie_iff", "Reconfigure.geometric", "Reconfigure.finite_strict", "Reconfigure.saturation_stay", "Reconfigure.example_gains", "Reconfigure.five_minutes", "Reconfigure.fast_always_stay"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Is it worth changing routes for a single hold?

Consider one interval of $L>0$ service slots. Exactly one of two ports works
in each slot. The controller knows the full history through a sign reported
$d$ slots before forwarding. It must hold one port for the interval. Changing
the installed port costs $c=C/Q$ missed-service equivalents, paid once, with
$Q>0$. The objective is expected missed services plus that charge. There is
no terminal value for the installed route in this calculation.

Let the working port stay or flip with weights $s,f$ at every history, with
$0\le f\le s$ and $s+f>0$. Write $\rho=(s-f)/(s+f)$. The entire expected
benefit of using the reported port over the other port is

$$
G_L=\sum_{i=0}^{L-1}\rho^{d+i}.
$$

**If the installed port agrees with the report, keep it.** When they
disagree, switch if $c<G_L$, keep the installed port if $c>G_L$, and choose
either at equality. If $c=G_L=0$, both ports tie even on agreement.

At offset $i$, the reported port misses with probability
$(1-\rho^{d+i})/2$. The other port misses with the complementary probability.
Thus the two expected miss counts before any charge are $(L-G_L)/2$ and
$(L+G_L)/2$. The calculation sums losses on the same history tree. It
requires no independence between service slots.

## Why a longer interval can stop helping

Each additional slot adds $\rho^{d+L}$ to the benefit. The exact remainder satisfies

$$
(1-\rho)G_L+\rho^{d+L}=\rho^d.
$$

For $0\le\rho<1$, the benefit tends to $\rho^d/(1-\rho)$. At or above
that cost, staying is optimal for **every** positive interval length.
For $0<\rho<1$ the bound is strict at each finite length. With no flips
$G_L=L$. With independent fair states $G_L=0$ for any positive age, and a
fresh report helps only in the first slot, giving $G_L=1$.

## Five-minute examples

Take one service opportunity per minute, a report two minutes old, an
installed port that disagrees with it, and a charge of one service. The
transition probabilities are illustrative. Each row evaluates one hold.

| Flip probability per minute | Hold | Benefit $G_L$ | Decision | Benefit ceiling |
|---|---:|---:|---|---:|
| 1/4 | 5 min | 31/64 = 0.484375 | Stay | 1/2 |
| 1/10 | 5 min | 33616/15625 = 2.151424 | Switch | 16/5 |
| 1/10 | 1 min | 16/25 = 0.64 | Stay | 16/5 |

For the fast chain, switching costs more than it could recover at any hold
length. At a reduced charge of 31/64 the two five-minute choices tie. For
the slower chain the five-minute switch saves 1.151424 net services.

## What the Lean proof checks

In [Reconfigure.lean](../../lean/Sea/Reconfigure.lean), namespace *Reconfigure*, the horizon is
$H=d+L-1$ and all continuations have total mass $W=(s+f)^H$.
The theorem **held_exact** identifies the weighted miss counts on the
physical history tree. **series_sum** and **gain_sum** give the sums,
with *gain* equal to $W G_L$. **service_balance** relates both expected miss
counts to that gain. **cost_exact** includes the one-time charge
and scales the expected cost by $QW$. **stay_optimal**, **switch_optimal**,
**switch_strict** and **tie_iff** compare all active routes. **geometric**
proves the finite remainder identity and **saturation_stay** proves the
uniform cost test. **example_gains**, **five_minutes** and
**fast_always_stay** check the examples using exact integers.

An additive charge measures a fixed cost of changing routes. A blackout
that suppresses actual service can overlap slots already destined to fail.
Queue overflow, packet loss during such a blackout, and the continuation
value of the installed port in later intervals require separate accounting.

## Connected nodes

- Uses [Prediction at the age of actual use](../sea/forecast.md)
- Uses [Exactly when delays and fixed updates force a loss](locked.md)
- Enables [Which future reviews change the decision now?](review.md)
- [Research index](../../INDEX.md)
