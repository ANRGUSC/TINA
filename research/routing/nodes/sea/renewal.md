---
id: "sea-renewal"
title: "One copy inequality and one redraw inequality control every horizon"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-epochs"]
enables: ["sea-lanes", "sea-renewal-flags", "sea-three"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Renewal.lean", "theorems": ["Routing.Renewal.Process.branch_const", "Routing.Renewal.Process.branch_add", "Routing.Renewal.Process.branch_scale", "Routing.Renewal.Process.branch_le", "Routing.Renewal.Certificate.one", "Routing.Renewal.Certificate.joinCosts", "Routing.Renewal.Certificate.tail_bound", "Routing.Renewal.Certificate.bound", "Routing.Renewal.Certificate.strict", "Routing.Renewal.Process.tree_const", "Routing.Renewal.Process.traces_mass", "Routing.Renewal.Process.tree_add", "Routing.Renewal.Process.play_stat", "Routing.Renewal.Process.finish_stat", "Routing.Renewal.Faithful.tail_paths", "Routing.Renewal.Faithful.total_paths", "Routing.Renewal.Faithful.total_stat", "Routing.Renewal.Certificate.mixture", "Routing.Renewal.Certificate.mixture_strict"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# One copy inequality and one redraw inequality control every horizon

[Renewal.lean](../../lean/Sea/Renewal.lean) compares two systems driven by a common mask. The mask is drawn initially from an arbitrary weighted list of mass $W$. On each later step it is copied with probability $c/(c+r)$ or redrawn with probability $r/(c+r)$. Redraws may reproduce the same mask. A policy can see the first mask, the joint state and the full past. It chooses before the next innovation. The comparison rule is built into the transition. All state spaces can be infinite.

A certificate supplies a nonnegative potential $V$ of the joint state. Add the new potential to the local cost and the old potential to remote cost. Require that on each copy the adjusted local cost is no greater, on a redraw it saves at least $\delta/W$ in expectation for **each** chosen command, and its first-step disadvantage including potential is at most $I/W$. These are precisely the fields of `Certificate`. They impose no restriction on how the next command uses the past.

The theorem `Certificate.one` averages the two inequalities. Induction on the remaining horizon, carrying the entire action and mask history, telescopes the potential. Dropping the terminal potential gives `Certificate.bound` for $1+n$ epochs,

$$
 W\,\mathbb E[D_R-D_G]\ge n\delta\frac{r}{c+r}-I.
$$

The formal totals use denominator $W[W(c+r)]^n$. With positive mass and $nr\delta>(c+r)I$, `Certificate.strict` gives strict order. `Certificate.mixture` permits a private seed drawn before the masks. To use the totals as functions of a single exogenous trace, `Faithful` requires that the process really retains the last mask. `Faithful.total_paths` and `Faithful.total_stat` then identify the recursive sums with integrated path costs and accumulated state counters.

## Connected nodes

- Uses [What survives a third relay epoch?](../../anchors/epochs.md)
- Enables [When long holds favor queue observations on parallel relays](lanes.md)
- Enables [What a fixed set of redraw dates guarantees](renewal-flags.md)
- Enables [How much a held controller loses when a mask is redrawn](three.md)
- [Research index](../../INDEX.md)
