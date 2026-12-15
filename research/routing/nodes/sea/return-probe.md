---
id: "sea-return-probe"
title: "The loss from forcing a single probe"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-multi-graph", "sea-multi-drift", "anchor-return", "friction-return-low"]
enables: ["oracle-return", "sea-return-compare", "proof-return-flag", "proof-return-rank", "proof-return-spares", "proof-return-unequal", "sea-return-rank"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/ReturnProbe.lean", "theorems": ["Routing.ReturnProbe.opener", "Routing.ReturnProbe.Model.exchange", "Routing.ReturnProbe.Cover.extend", "Routing.ReturnProbe.transport", "Routing.ReturnProbe.force", "Routing.ReturnProbe.Step.branches", "Routing.ReturnProbe.Step.propagate", "Routing.ReturnProbe.Step.preserve", "Routing.ReturnProbe.Step.stationary", "Routing.ReturnProbe.Rounds.bounds", "Routing.ReturnProbe.Rounds.loss"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["H76"]
---

# The loss from forcing a single probe

In the [labelled program](../proofs/multi-graph.md) let exit $i$ work
with probability $s_i>0$ on a fresh draw and put $q_i=1-s_i$.
Assume independence across exits. The probabilities may differ.
The controller maximizes $\lambda y-f$. Write $P_iV(x)$ for the
mean after testing an unmarked $i$ at $x$.

**For every Bellman solution with a tight row at each state,**
$$
 0\le V(x)-P_iV(x)\le q_i/s_i .
$$
This holds for stationary biases, discounted values and finite numbers
of holds starting from terminal value zero. The statement covers both
hidden redraws and announcements after opening. No rank or matching
exchange property is needed. The bound is sharp already on one label
at $\lambda=0$. The stationary biases at empty, working and failed
marks are then $0,0,-1/s_i$ with gain zero.

## Comparing compulsory tests

A copy schedule can ignore an additional working mark. An additional
failed resident costs one unit per slot and joins the opening batch
on the next fresh draw. Expose its outcome first, keeping all original
tests in that batch. If this extra resident fails again, the original
test tree follows. If it succeeds, every test after the opener is
released. In the announced model both branches stop after opening.

Suppose the continuation value $V$ obeys the probe inequalities, and
its loss on testing $i$ is at most $m$ everywhere. The original fresh
tree never tests $i$. Imagine forcing $i$ and running that whole tree
on both outcomes. Independence and commutation of distinct marks give
the same mean as probing $i$ at every original leaf. The loss is thus
at most $m$. Removing the tests released on success can only raise
this mean, by the probe inequalities applied backwards from the leaves.

## From one hold to the whole recursion

Let $W$ be the new optimal value with continuation $V$, discounting
each hold transition by $0\le\gamma\le1$. At a tight hold the same
schedule gives
$$
 W(x)\le W(x+i^+),\qquad
 W(x)\le W(x+i^-)+1+\gamma m .
$$
Consequently the loss at $x$ is at most $q_i(1+\gamma m)$. At a tight
probe of $i$ the loss is zero. At a tight probe of $j\ne i$ the
controller can still probe $j$ after either outcome of $i$. The loss
is therefore bounded by the mean of the two losses after probing $j$.
Induction on the number of remaining free labels proves the bound
at all states. Nonnegativity is the probe row itself.

Starting from zero, the bound $m=q_i/s_i$ is preserved at every round.
For a stationary solution subtract the gain from every hold reward
and set $W=V$. The largest loss $m$ exists by finiteness. It satisfies
$m\le q_i(1+\gamma m)$, giving the claim even at $\gamma=1$.
This argument needs no convergence of value iteration. It controls
the mean over the two new marks, leaving their separate signs open.

## Formal scope

[ReturnProbe.lean](../../lean/Sea/ReturnProbe.lean) uses the
[compulsory batch trees](multi-drift.md). The model assumes that
different marks commute, that a probe reduces the remaining height,
and that a hold can be reused with the two changes just described.
The opening lemma proves the cut for the slot tree itself. The file
checks the comparison of trees, the induction over probes and rounds,
and the maximum argument for stationary solutions. It takes Bellman
solutions as input. The identification of the menu with queue actions
is the schedule argument above.

Lean uses integer weights $U_i,D_i$ proportional to $s_i,q_i$.
One failed resident costs $K$ units and the allowance $C_i$ satisfies
$U_i C_i=D_i K$. For rational data and rational values choose a common
scale clearing the values, rewards, allowances and the finitely many
conditional means. The proof for real data is the expectation argument
above.

## Connected nodes

- Uses [An exact certificate for hidden changes on a matching graph](../proofs/multi-graph.md)
- Uses [A finite upper bound from the first slot that reveals a redraw](multi-drift.md)
- Uses [Can a sender keep the same schedule after silence?](../../anchors/return.md)
- Uses [Every tight solution can be monotone in the live marks](../friction/return-low.md)
- Enables [When a failed resident is worth more than a working relay](../oracles/return.md)
- Enables [Comparing a failed mark, no mark and a working mark](return-compare.md)
- Enables [How much can perfect change notifications save on an arbitrary graph?](../proofs/return-flag.md)
- Enables [A return theorem through rank five for fair exits](../proofs/return-rank.md)
- Enables [Exact hidden prices with few extra relays](../proofs/return-spares.md)
- Enables [An exact price criterion with unequal exit probabilities](../proofs/return-unequal.md)
- Enables [Paying for additional tests with a saved retry](return-rank.md)
- [Research index](../../INDEX.md)
