---
id: "sea-renewal-flags"
title: "What a fixed set of redraw dates guarantees"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-renewal"]
enables: ["proof-segments", "sea-odds"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/RenewalFlags.lean", "theorems": ["Routing.Renewal.Certificate.flagTail_bound", "Routing.Renewal.Certificate.bonus_bound", "Routing.Renewal.Certificate.flags_bound", "Routing.Renewal.mixFlags.mass", "Routing.Renewal.mixFlags.add", "Routing.Renewal.mixFlags.scale", "Routing.Renewal.mixFlags.swap", "Routing.Renewal.mixFlags.constant_cost", "Routing.Renewal.Process.mix_tail", "Routing.Renewal.Process.mix_total", "Routing.Renewal.Process.flagTree_const", "Routing.Renewal.Process.flagTraces_mass", "Routing.Renewal.Process.flagTree_add", "Routing.Renewal.Faithful.flagTail_paths", "Routing.Renewal.Faithful.flags_paths", "Routing.Renewal.Faithful.flags_stat", "Routing.Renewal.Certificate.enter_bound", "Routing.Renewal.Certificate.enter_strict", "Routing.Renewal.mixFlags.mono", "Routing.Renewal.mixFlags.congr", "Routing.Renewal.mixFlags.expand", "Routing.Renewal.slice.strict", "Routing.Renewal.slice.cons", "Routing.Renewal.slice.no_redraw", "Routing.Renewal.slice.first", "Routing.Renewal.placements_zero", "Routing.Renewal.placements_succ", "Routing.Renewal.placements_scale", "Routing.Renewal.slice.later", "Routing.Renewal.placements_pos", "Routing.Renewal.slice.add", "Routing.Renewal.slice.scale", "Routing.Renewal.slice.constant", "Routing.Renewal.slice.mono", "Routing.Renewal.slice.compare", "Routing.Renewal.slice.compare_strict"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# What a fixed set of redraw dates guarantees

A mask can repeat on a fresh draw. Counting changes of value would miss such events. Instead mark every transition by the source of the new mask. In [RenewalFlags.lean](../../lean/Sea/RenewalFlags.lean), a true flag draws from the law and a false flag copies. The same [one-epoch checks](renewal.md) apply after fixing any word of flags.

## A comparison for each word

Take $n$ transitions after the first traffic mask. For a fixed word $b$, let $k$ be its number of redraws. With $W$ the mass of the mask law, the two conditional expected costs satisfy

$$
W\,\mathbb E[D_R-D_G\mid b]\ge k\delta-I.
$$

Each copy carries weight $W$ and each redraw sums against the full law of mass $W$. Including the first mask, every word thus has mass $W^{n+1}$. The integer inequality in `Certificate.flags_bound` multiplies the right side by $W^n$ when comparing unnormalized totals. The potential cancels exactly as in the unconditional proof. The bound holds for the weighted mean over masks for each word. It need not hold on each individual mask sequence.

Now also mark the transition **into** the first traffic epoch by $b_0$. Suppose the first mask has the same marginal law in either case and the initial comparison has the stronger allowance $I-J$ whenever $b_0=1$. For example, an independent redraw can leave the first command fixed before that mask is available. Prove the improved initial check for such commands. `Certificate.enter_bound` then gives

$$
W\,\mathbb E[D_R-D_G\mid b_0,b]\ge J b_0+\delta k-I.
$$

If $J>I$ and $\delta>I$, every word containing at least one redraw gives a strict comparison by `Certificate.enter_strict`. With $I=7$, $J=15$ and $\delta=8$, a single later redraw leaves at least one unit of credit, and a single entering redraw leaves at least eight. The all-copy word requires a separate argument. An entering flag earns no extra credit without the stronger initial inequality.

## Recovering the original weights

For a common policy, `Process.mix_total` sums the conditional totals with weight $c$ for each copy and $r$ for each redraw and recovers the original process exactly. `Faithful.flags_paths` and `flags_stat` relate the conditional totals to deterministic path replay and cumulative counters. `Process.flagTraces_mass` gives the common mass. A policy tailored separately to each flag word may supply a bound for that word. Combining those policies into one feasible controller requires the corresponding information at the decision times.

Let $F(b)$ be any natural-valued statistic of a word of length $N$. Write $S_{N,k}(F)$ for its sum over words containing $k$ redraws. The theorem `mixFlags.expand` gives

$$
\sum_b c^{N-|b|_1}r^{|b|_1} F(b)
=\sum_{k=0}^N c^{N-k}r^k S_{N,k}(F).
$$

Thus each coefficient includes every placement of its $k$ redraws. `slice.no_redraw` isolates the all-copy word. `slice.strict` preserves strict comparison of two statistics for every nonempty group where the comparison holds on all its words.

## If the first and later credits differ

For $N=n+1$ dates including the entering date, the group with $K=k+1$ redraws has $\binom{n+1}{k+1}$ words. The entering flag is true on $\binom nk$ of them. The number of later redraws summed over those words is $n\binom nk$. These counts follow from `placements_succ`, `placements_scale`, `slice.first` and `slice.later`.

Under uniform weighting of the placements at fixed $K$, the mean credit before paying $I$ is $K(J+n\delta)/N$. For $1\le K\le N$, `slice.compare_strict` proves strict improvement whenever $NI<K(J+n\delta)$. This test remains useful when one kind of redraw alone cannot cover the first epoch.

## Connected nodes

- Uses [One copy inequality and one redraw inequality control every horizon](renewal.md)
- Enables [One crossing at every horizon of at least two epochs](../proofs/segments.md)
- Enables [When the optimized loss gap can cross zero only once](odds.md)
- [Research index](../../INDEX.md)
