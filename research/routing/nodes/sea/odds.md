---
id: "sea-odds"
title: "When the optimized loss gap can cross zero only once"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-renewal-flags"]
enables: ["proof-epoch-entry", "proof-segments"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Odds.lean", "theorems": ["Routing.Odds.increasing", "Routing.Odds.envelope", "Routing.Odds.two_minima", "Routing.Odds.pick_mem", "Routing.Odds.pick_le", "Routing.Odds.finite_envelope", "Routing.Odds.minimum", "Routing.Odds.fixed_minimum", "Routing.Odds.eval_coefficients", "Routing.Odds.positive_of_words", "Routing.Odds.flag_increasing", "Routing.Odds.flag_envelope", "Routing.Odds.flag_minimum", "Routing.Odds.entry_increasing", "Routing.Odds.eval_scale", "Routing.Odds.denominators", "Routing.Odds.flag_denominators", "Routing.Odds.flag_crossing", "Routing.Odds.all_copy", "Routing.Odds.all_redraw", "Routing.Odds.all_redraw_strict"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# When the optimized loss gap can cross zero only once

Let $p$ be the copy probability at each of $N\ge1$ dates. A redraw has probability $1-p$. Suppose that **every word containing at least one redraw gives a strictly larger conditional expected loss for each controller than for a fixed benchmark**. The all-copy word may favor the controller.

Then the optimized difference, controller minus benchmark, can change sign at most once as $p$ decreases. The minimizing controller can change with $p$. The quantity that increases strictly is the difference divided by $p^N$ for $p>0$. The unscaled difference has the same sign.

## From words to coefficients

Give every flag word the same positive denominator $B$ for its conditional expected costs. For each fixed policy let $R_k$ be the sum of its cost numerators over all words with $k$ redraws and $G_k$ the corresponding sum for the benchmark. These sums already include all placements. The [redraw count identities](renewal-flags.md) justify grouping the words this way.

For $p>0$ put $z=(1-p)/p$. If $D_R,D_G$ are the cumulative losses, then

$$
\frac{B}{p^N}\mathbb E[D_R-D_G]
=\sum_{k=0}^N (R_k-G_k) z^k.
$$

Every nonconstant coefficient is positive by hypothesis. For $0\le u<v$, the increase is $\sum_{k=1}^N(R_k-G_k)(v^k-u^k)>0$. The constant coefficient cancels. It suffices to prove positivity of the grouped coefficients even if some individual words admit ties or reversals.

[Odds.lean](../../lean/Sea/Odds.lean) proves `increasing` for natural-valued coefficient rows. For rational odds $x/D$ with $D>0$, `eval` sums $D^{N-k}x^k R_k$. Compare the two differences by moving each subtracted term to the other side. This preserves the sign of negative differences. `denominators` compares $x/D<y/E$ by clearing both denominators. `entry_increasing` starts from the conditional first-epoch bonus and later redraw credit, each greater than the initial allowance, and derives the strict inequality from the one-epoch certificate.

## Optimizing whole policies

Write $H_a(z)$ for the difference polynomial of a policy $a$. If $a$ minimizes at $u$ and $b$ minimizes at $v$, then

$$
\min_j H_j(u)=H_a(u)\le H_b(u)<H_b(v)=\min_j H_j(v).
$$

Only the row for $b$ needs the strict coefficient test for this pair of points. `envelope` uses the first weak inequality. `finite_envelope` finds the two minima on an arbitrary nonempty list by comparing signed differences. `flag_minimum` takes a fixed benchmark and any nonempty type of controller policies, using the existence of a minimum for integer cost at each rational evaluation point.

If **both** sides optimize, a sufficient coefficient check concerns the remote optimizer at $v$ paired with the local optimizer at $u$. In that case $R^*(u)\le R_{b}(u)$ and $G^*(v)\le G_{a}(v)$ for these two winners. Apply the fixed-pair inequality to $R_b-G_a$. This is `two_minima`. The theorem `minimum` supplies the minima when all pairs pass the test. A certificate against a single benchmark only settles the comparison against that benchmark.

## Endpoints and scope

`flag_crossing` proves that once the benchmark ties or beats the controller optimum at a finite rational value of the redraw odds, it wins strictly at every larger rational value. `all_copy` handles $p=1$. At $p=0$ all dates redraw and `all_redraw_strict` proves strict improvement directly.

For a finite policy set the real-valued minimum of the polynomials is continuous. Thus strict endpoint signs in opposite directions also give existence of a unique real crossing. This continuity argument is separate from the Lean comparisons of rational evaluations. A zero need not be rational.

The rows must describe the same available policies at both evaluations. All dependence on $p$ must enter through the included flag probabilities. If additional monitoring history changes the conditional distribution within a word as $p$ varies, include that dependence in the calculation or justify a separate reduction first.

## Connected nodes

- Uses [What a fixed set of redraw dates guarantees](renewal-flags.md)
- Enables [From relay actions to a strict comparison of optimized losses](../proofs/epoch-entry.md)
- Enables [One crossing at every horizon of at least two epochs](../proofs/segments.md)
- [Research index](../../INDEX.md)
