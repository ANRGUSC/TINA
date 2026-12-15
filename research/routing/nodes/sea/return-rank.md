---
id: "sea-return-rank"
title: "Paying for additional tests with a saved retry"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-multi-graph", "sea-return-probe", "sea-return-compare"]
enables: ["proof-return-rank", "proof-return-unequal"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/ReturnRank.lean", "theorems": ["Routing.ReturnRank.Fresh.batch", "Routing.ReturnRank.rank", "Routing.ReturnRank.gates", "Routing.ReturnRank.extra", "Routing.ReturnRank.Batch.onSuccess", "Routing.ReturnRank.Batch.later", "Routing.ReturnRank.Batch.mismatch", "Routing.ReturnRank.Batch.loss", "Routing.ReturnRank.Pair.both", "Routing.ReturnRank.Pair.opener", "Routing.ReturnRank.Pair.inner", "Routing.ReturnRank.Pair.outer", "Routing.ReturnRank.Pair.payment", "Routing.ReturnRank.Extension.hold", "Routing.ReturnRank.Extension.signs", "Routing.ReturnRank.Extension.finite", "Routing.ReturnRank.Extension.stationary", "Routing.ReturnRank.Extension.forget"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["H80"]
---

# Paying for additional tests with a saved retry

Use the [hidden labelled program](../proofs/multi-graph.md) with
independent bits, live probabilities $s_j>0$ and odds
$c_j=(1-s_j)/s_j$. Write $x^-,x^+$ for the states obtained by marking
one untested label failed or working. For each hold at $x^-$, suppose
a replacement at $x^+$ earns at least one more unit on a copy.
A sufficient condition for comparing the two holds is that the mean
fresh continuation of the replacement falls by at most one.

## Comparing two observation trees

Order each simultaneous batch without discarding any test in the
batch. When both trees ask about the same label, compare their
continuations separately at the two outcomes and average the
bounds. These common tests may occur at different slot positions
in the two schedules.

At a node where the trees separate, the [probe inequalities](return-probe.md)
bound the old mean by the value of stopping there. Each remaining
test $j$ in the new tree costs at most $c_j$ in conditional expectation.
If its two child budgets are $p_+,p_-$, the required budget is
$$
 c_j+s_jp_++(1-s_j)p_-.
$$
This rule applies even if the old tree has already stopped. It also
covers the case in which another resident reveals a change but a new
test in that same batch must still run.

## Two ways to pay

With **unequal probabilities**, suppose the common opening tests
include a working label $a$ and the replacement tests an additional
batch $D$ only on agreement. The budget needed at the root is at
most $s_a\sum_{j\in D}c_j$. It suffices that this be at most one.
With common $s$, $q=1-s$ and at most $M-1$ additional labels, the
simpler condition $q(M-1)\le1$ suffices.

With **common probabilities**, consider instead $q(M-2)\le1$ and
put $c=q/s$. The following bounds allow a later decision to depend
on another test.

* One test followed only on success by at most $M-2$ others costs
  at most $c[1+s(M-2)]\le c+1$. Reaching this branch only on an
  earlier success gives $q[1+s(M-2)]\le1$.
* At most $M-1$ tests charged only after two specified successes
  cost at most $s q(M-1)\le s(1+q)\le1$.
* If $M\ge4$, then $q\le1/2$ and $c\le1$. Thus even a compulsory
  additional simultaneous test on a mismatch fits the saved unit.

The bound of $c+1$ can be passed to an earlier test with zero budget
on its failure branch because $s(c+1)=1$. That earlier test can be
the very first one, including when there were no other residents.

## Formal scope

[ReturnRank.lean](../../lean/Sea/ReturnRank.lean) uses integer success
and failure weights $U_j,D_j$, a resident cost $K$ and allowances $C_j$
satisfying $U_j C_j=D_jK$. It checks both tree inductions, the scaled
rank inequalities and the comparison of hold rewards plus fresh
continuations. Discounting the fresh continuation by a factor between
zero and one preserves the result.

Induction on the remaining untested labels gives
$V(x^-)\le V(x)\le V(x^+)$ at finite horizons and for every stationary
Bellman solution with tight choices everywhere. Adding back omitted
working marks proves equality and transfer of tightness whenever the
same hold remains available at the smaller state.

The formal input includes the Bellman rows, a replacement schedule,
its copy reward improvement and paired trees with a valid branch
budget. A reordered old tree must preserve its mean. The matroid
constructions of the schedules, their alignment by reordering
simultaneous tests and the implementation by the queue controller
are separate mathematical arguments.

## Connected nodes

- Uses [An exact certificate for hidden changes on a matching graph](../proofs/multi-graph.md)
- Uses [The loss from forcing a single probe](return-probe.md)
- Uses [Comparing a failed mark, no mark and a working mark](return-compare.md)
- Enables [A return theorem through rank five for fair exits](../proofs/return-rank.md)
- Enables [An exact price criterion with unequal exit probabilities](../proofs/return-unequal.md)
- [Research index](../../INDEX.md)
