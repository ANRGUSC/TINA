---
id: "sea-rate-dual"
title: "One supporting line certifies a delivery floor"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-rate"]
enables: ["proof-queue-support", "friction-rate", "proof-queue-rate", "proof-rate-frontier", "proof-rate-special", "oracle-rate-audit"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/RateDual.lean", "theorems": ["Routing.RateDual.mix", "Routing.RateDual.mix_tight", "Routing.RateDual.infeasible", "Routing.RateDual.lower", "Routing.RateDual.pooled", "Routing.RateDual.equality", "Routing.RateDual.optimal", "Routing.RateDual.coin_mass", "Routing.RateDual.coin_floor", "Routing.RateDual.two_point"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["H56"]
---

# One supporting line certifies a delivery floor

Suppose a sender must deliver at least $g>0$ packets in expectation.
Write $y=\mathbb E Y$ and $t=\mathbb E T$ for its deliveries and
attempts. An initial private seed may choose among deterministic
programs. The [three-offer example](../../anchors/rate.md) shows why
excluding programs with $y<g$ before averaging can lose the optimum.

**A certificate for cost $r$ uses a price $\theta\ge r$.** Check every
deterministic program in the chosen information class against
$$
  \mathbb E[T-\theta Y] \ge -(\theta-r)g.
$$
The seed is independent of traffic, so its weighted average satisfies
the same inequality. Every feasible mixture consequently has
$$
  t-r y \ge (\theta-r)(y-g) \ge 0.
$$
Feasibility gives $y>0$, so $t/y\ge r$. A zero-delivery program needs
no ratio of its own. If every deterministic program delivers strictly
less than $g$, the finite problem is infeasible even with randomization.

## Recognizing equality

A feasible mixture attains $r$ exactly when the supporting inequality
is tight and either $y=g$ or $\theta=r$. In particular a slack floor
forces the price to equal the pooled ratio. With a binding floor one
must allow the price to exceed it.

Suppose tight programs have deliveries $a\le g\le b$ with $a<b$.
Give the second program probability $(g-a)/(b-a)$, and the first the
remaining probability. This uses a single independent draw before
traffic. Its delivery mean is $g$ and its supporting inequality stays
tight. An endpoint with $a=g$ or $b=g$ needs no randomization.
The same averaging argument holds with real weights, as it uses
linearity and a nonnegative multiplier.

For the queue sender on three offers, take $g=9/4$,
$r=575/216$ and $\theta=67/24$. The supporting line becomes
$67y\le24t+7$. It passes through $(1,5/2)$ and $(5/2,107/16)$.
The second program gets weight $5/6$. Merely checking $t\ge r y$
for every deterministic rule would fail on the one-packet endpoint.

## Exact verification

[RateDual.lean](../../lean/Sea/RateDual.lean) uses the finite weighted
laws in [Decision.lean](../../lean/Sea/Decision.lean). Scale means and
target by one common factor to obtain integer counts. For price
parameters $(d,u,k)$ the ratio is $u/d$, the multiplier is $k/d$ and
the tested price is $(u+k)/d$. Here $d>0$ and $u,k\ge0$. With total
seed weight $n$, weighted counts $Y_*,T_*$ and scaled target $G$,
the exact comparison is
$$
 (u+k)Y_* \le dT_* + k n G.
$$
The target gets the full seed mass even when some programs never
deliver. Theorems `mix` and `mix_tight` sum the comparisons over
arbitrary finite integer weights, including zero weights and repeated
entries. This covers rational mixtures after clearing denominators.
Theorems `infeasible`, `lower` and `pooled` check feasibility and
positive denominators. Theorems `equality` and `optimal` give the
equality conditions and a comparison by cross-products. Theorems
`coin_mass`, `coin_floor` and `two_point` verify the explicit
attaining mixture. The module checks a supplied supporting inequality.
Determining the price and proving the bound on every admissible
deterministic program remain specific to the routing problem.

## Connected nodes

- Uses [When can a private coin save attempts?](../../anchors/rate.md)
- Enables [How to price queue histories using the full mask posterior](../proofs/queue-support.md)
- Enables [Can one lost admission pay for a skipped test?](../friction/rate.md)
- Enables [The optimal queue sender has three operating regimes](../proofs/queue-rate.md)
- Enables [An exact finite optimizer for a required delivery rate](../proofs/rate-frontier.md)
- Enables [From packet transitions to two optimal private coins](../proofs/rate-special.md)
- Enables [Replaying the delivery-floor and graph results](../oracles/rate-audit.md)
- [Research index](../../INDEX.md)
