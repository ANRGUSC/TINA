---
id: "sea-return-compare"
title: "Comparing a failed mark, no mark and a working mark"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-multi-graph", "sea-return-probe"]
enables: ["proof-return-flag", "sea-return-rank"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/ReturnCompare.lean", "theorems": ["Routing.ReturnCompare.Omit.bounds", "Routing.ReturnCompare.Flagged.update", "Routing.ReturnCompare.Flagged.finite", "Routing.ReturnCompare.Flagged.compare", "Routing.ReturnCompare.Flagged.stationary", "Routing.ReturnCompare.Flagged.path", "Routing.ReturnCompare.Flagged.lower", "Routing.ReturnCompare.Flagged.forget"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["H78"]
---

# Comparing a failed mark, no mark and a working mark

Use the [labelled program](../proofs/multi-graph.md) with a redraw
announcement **after the opening batch**. On each draw the bits are
independent with success probabilities $s_i>0$ and $q_i=1-s_i$.
Take $\lambda\ge0$ in the score $\lambda y-f$. At marks $x=(F,L)$
with $i$ untested, let $x^-$ add the failed mark $i$ and $x^+$ add
the working mark $i$.

Every stationary Bellman solution with a tight row at each state obeys
$$
 V(x^-)\le V(x)\le V(x^+),\qquad
 V(x^+)-V(x^-)\le \lambda+1+q_i/s_i=\lambda+1/s_i.
$$
The same inequalities hold for finite backward recursion with zero
terminal reward, and with a discount on hold transitions.

## Three comparisons

A compulsory opening test can be deleted while keeping the other
tests in order. Their outcomes have the same law on either branch
of the deleted test. Equivalently perform that test last and compare
values at the leaves. By the [single-probe bound](return-probe.md),
the deletion raises the mean by between zero and $q_i/s_i$.
Independence and release at the end of the opening batch justify
this reordering.

Induct on the number of unmarked labels at $x$. In each comparison
start with a tight action on the side to be bounded above. Whenever
that action probes $j\ne i$, take the same probe on the other side.
The two outcomes have identical weights in the two states, and the
comparison holds at each child by induction.

1. For $V(x^-)\le V(x)$, a tight hold at $x^-$ can drop the resident
   retry. This saves one unit on the copy and deletes one compulsory
   test on a draw.
2. For $V(x)\le V(x^+)$, a tight hold at $x$ can ignore the working
   mark. If the tight action probes $i$, its mean is
   $s_iV(x^+)+q_iV(x^-)$. The first inequality and $s_i>0$ suffice.
3. For the difference bound, take a tight hold at $x^+$ and remove
   all sends to $i$. The remaining sends are feasible at $x^-$.
   Replacement by retries costs one unit plus at most $\lambda$ lost
   reward over the epoch in per-slot units. If $i$ was sent on opening,
   the fresh batch is unchanged. Otherwise add its compulsory retry,
   losing at most $q_i/s_i$ in expectation.

The third comparison relies on the announcement. With hidden redraws,
a different expected outcome on opening can change which later tests
are compulsory.

## Consequences for a stationary bias

Normalize the empty value to zero. Add the marks one at a time.
Working marks never decrease the value, and each failed mark lowers it
by at most its own difference bound. Therefore
$$
 V(F,L)\ge-\sum_{i\in F}(\lambda+1/s_i).
$$
For a common success probability this becomes
$V(F,L)\ge-(\lambda+1/s)|F|$.

If a tight schedule uses only $P\subseteq L$, its copy reward and
fresh tree are available unchanged at $(F,P)$. The hold inequality
there gives $V(F,P)\ge V(F,L)$. Adding working marks gives the other
direction, so the very same hold remains tight.

[ReturnCompare.lean](../../lean/Sea/ReturnCompare.lean) checks deletion
at any position of a batch, the three coupled comparisons, the bound
along a sequence of marks and transfer of tightness. As in the
single-probe proof, Lean uses scaled integers and takes the Bellman
rows as input. Its extra menu hypotheses express deletion of a retry
and replacement of sends by retries. The schedule arguments above
verify these hypotheses for the announced matching model.

## Connected nodes

- Uses [An exact certificate for hidden changes on a matching graph](../proofs/multi-graph.md)
- Uses [The loss from forcing a single probe](return-probe.md)
- Enables [How much can perfect change notifications save on an arbitrary graph?](../proofs/return-flag.md)
- Enables [Paying for additional tests with a saved retry](return-rank.md)
- [Research index](../../INDEX.md)
