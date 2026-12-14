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

A controller chooses an action before the next network mask is drawn. Give it the entire joint state, the full history of actions and masks, and even the first mask before it starts. **A comparison of two one-epoch costs can still force a positive cumulative loss gap against every such controller.** The proof carries the queues and installed routes across boundaries.

Let $w$ be a finite mask law with positive total weight $W$. The first mask has law $w/W$. On each later epoch, copy the preceding mask with probability $c/(c+r)$ or redraw independently from $w/W$ with probability $r/(c+r)$, with $c+r>0$. A redraw can repeat the same mask. Conditional on the past and the action, the weight of a transition from mask $x$ to mask $m$ is

$$
cW\mathbf1_{m=x}+r w(m).
$$

Both systems use this same realization. Correlation among components of a mask is unrestricted. In [Renewal.lean](../../lean/Sea/Renewal.lean), `Process` specifies the joint state, first epoch and subsequent transitions. A state can include the internal memory of either system. It can also be restricted to states satisfying an invariant.

## Three checks

Let $R$ and $G$ be the epoch costs of the controller and the comparison rule. For each entering state $s$, action $a$ and mask $m$, write $s'_m$ for the updated state and $R_m,G_m$ for the costs. Choose a nonnegative potential $V$, a redraw credit $\delta$ and an initial allowance $I$.

1. For a copy of the previous mask $x$, prove $G_x+V(s'_x)\le R_x+V(s)$ for every $s,a$.
2. For a redraw, prove
   $$
   \sum_m w(m)(G_m+V(s'_m))+\delta
   \le \sum_m w(m)R_m+W V(s)
   $$
   for every $s,a$. The same action must be used throughout the sum.
3. For the first epoch, allow any action map $\alpha(m)$. With the designated initial costs and state update, prove
   $$
   \sum_m w(m)(G^0_m+V(s^0_m))\le \sum_m w(m)R^0_m+I.
   $$

These are the fields of `Certificate`. For a fixed local rule the application must also establish that the local cost and state update implement that rule. A theorem about joint costs alone cannot tell which information the local sender read.

## What this buys over a finite horizon

Let $D_R,D_G$ be cumulative costs over $1+n$ epochs and $Q=W(c+r)$. Multiplying the copy check by $cW$ and the redraw check by $r$ shows that each later epoch contributes at least $r\delta/Q$ to the conditional mean of $R-G+V(s)-V(s')$. Sum over histories. At every intermediate boundary the outgoing and incoming potentials cancel. The first epoch costs at most $I/W$ in the comparison, and the terminal potential is nonnegative. Thus

$$
\boxed{\mathbb E[D_R-D_G]\ge
\frac{n r\delta/(c+r)-I}{W}.}
$$

Consequently $nr\delta>(c+r)I$ suffices for strict improvement. For example, with $W=32$, $I=7$ and $\delta=8$, one later redraw in expectation suffices for a gap of at least $1/32$. The inequality by itself is silent about which rule wins when the lower bound is negative.

The Lean theorem `Certificate.bound` compares integer totals of common mass $WQ^n$. `Certificate.tail_bound` starts instead at any carried state $s$ and arbitrary past, with allowance $V(s)$ for the next $n$ epochs. `Certificate.strict` proves the strict threshold. No stationary queue distribution or long-run limit is needed.

## Policies and replay

The action at each later epoch is a function of the joint state and all past action-mask pairs, most recent first. The horizon and a fixed private seed may be parameters. The new mask enters the state update only after this action. `Certificate.mixture` and `mixture_strict` average over a finite seed law independent of the mask path. They also cover independent prior memory encoded in the seed. Extra information correlated with a future innovation requires checking the conditional law again.

`Faithful` requires the stored mask to equal the most recent realized mask after both initial and subsequent transitions. Under this condition, `Faithful.total_paths` identifies the recursive cost with a sum over exogenous mask sequences. `Process.traces_mass` proves the normalizer. When a state counter starts at the first cost and increases by each subsequent cost, `Process.finish_stat` proves equality on every path and `Faithful.total_stat` proves equality after weighting. The [fixed redraw analysis](renewal-flags.md) retains the locations of the redraws.

## Connected nodes

- Uses [What survives a third relay epoch?](../../anchors/epochs.md)
- Enables [When long holds favor queue observations on parallel relays](lanes.md)
- Enables [What a fixed set of redraw dates guarantees](renewal-flags.md)
- Enables [How much a held controller loses when a mask is redrawn](three.md)
- [Research index](../../INDEX.md)
