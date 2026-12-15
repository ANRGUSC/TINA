---
id: "sea-return-mass"
title: "How many working marks survive a fresh draw?"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-multi-graph"]
enables: ["proof-return-flag"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/ReturnMass.lean", "theorems": ["Routing.ReturnMass.Law.factor", "Routing.ReturnMass.Law.score", "Routing.ReturnMass.Tree.potential", "Routing.ReturnMass.Tree.live", "Routing.ReturnMass.Tree.attenuation"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["H77"]
---

# How many working marks survive a fresh draw?

Consider a finite adaptive sequence of distinct tests on one draw of
independent bits, each working with probability $s\in(0,1)$, and let
$q=1-s$. Starting from no marks, write $L$ and $F$ for the **counts**
of working and failed labels at stopping. In the
[labelled program](../proofs/multi-graph.md), $q^F$ is the probability
that every resident fails again on an independent redraw.

For every stopping rule,
$$
 q\,\mathbb E[q^F L]+\mathbb E[q^F]\le1.
$$
In particular $\mathbb E[q^F L]\le 1/q$ independently of the number
of labels. If every path makes at least $k$ tests, then also
$$
 \mathbb E[q^F]\le(1-sq)^k .
$$

## Two finite tree calculations

At current counts $l,f$, use the potential $q^f(1+ql)$.
Conditional on one more test its mean is
$$
 q^f\{s[1+q(l+1)]+q^2(1+ql)\}
 =q^f(1+ql)-q^f s q^2l .
$$
Thus stopping has mean potential at most its initial value of one,
by induction up the tree. The second estimate uses the factor
$s+q^2=1-sq$ in the mean of $q^f$ for each of the first $k$ tests.
Later tests can only decrease $q^f$. The order and decision to
continue may depend on all preceding observations. For simultaneous
batches take any fixed order inside each batch and keep the batch
compulsory. Private randomization can be fixed before applying either
estimate and averaged afterwards.

## When a hold forces many tests

Suppose every possible terminal hold in a calculation obeys the two
bias comparisons
$$
 -(\lambda+1/s)F\le V\le\lambda L-F-g
$$
for a common gain $g$ and $\lambda\ge0$. Then
$$
 g\le\lambda L+(\lambda+q/s)F
 \le(\lambda+q/s)(L+F).
$$
Hence the second estimate applies with
$k=\max\{0,\lceil g/(\lambda+q/s)\rceil\}$ whenever the tests start
empty and end at such a hold. This implication requires the bias
comparisons at every possible leaf.

[ReturnMass.lean](../../lean/Sea/ReturnMass.lean) checks both tree
inductions and the algebra of the hold implication. Its weights $U,D$
give $s=U/(U+D)$ and $q=D/(U+D)$. Each node carries an integer $z$
proportional to $q^f$, and the two terminal means are those of $z$
and $zL$. A common multiple clears these means for any fixed finite
tree with rational probabilities. The file takes the two bias bounds
as hypotheses. The derivation for arbitrary real probabilities is
given above.

## Connected nodes

- Uses [An exact certificate for hidden changes on a matching graph](../proofs/multi-graph.md)
- Enables [How much can perfect change notifications save on an arbitrary graph?](../proofs/return-flag.md)
- [Research index](../../INDEX.md)
