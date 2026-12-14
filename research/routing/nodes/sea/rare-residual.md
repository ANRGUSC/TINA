---
id: "sea-rare-residual"
title: "From Bellman residuals to a uniform horizon error"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-rare", "proof-efficiency"]
enables: ["proof-rare-general", "friction-rare", "hybrid-rare", "sea-rate-general"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/RareResidual.lean", "theorems": ["Routing.RareResidual.Within.add", "Routing.RareResidual.Within.mono", "Routing.RareResidual.row_upper", "Routing.RareResidual.initial", "Routing.RareResidual.lower_minimum", "Routing.RareResidual.minimum_le_row", "Routing.RareResidual.certify", "Routing.RareResidual.backup_upper", "Routing.RareResidual.nonexpansive", "Routing.RareResidual.telescope", "Routing.RareResidual.from_rows", "Routing.RareResidual.total_constant", "Routing.RareResidual.uniform", "Routing.RareResidual.rare"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["H49"]
---

# From Bellman residuals to a uniform horizon error

A table of approximate values can certify an optimal expected cost
without predicting which action the exact optimizer takes. For a
Bellman operator $T$, terminal payment $g$ and approximate tables $A_j$,
suppose
$$
 \|g-A_0\|_\infty\le b,\qquad
 \|T A_j-A_{j+1}\|_\infty\le\varepsilon_j
 \quad(0\le j<n).
$$
Then
$$
 \boxed{\displaystyle
 \|T^n g-A_n\|_\infty\le b+\sum_{j=0}^{n-1}\varepsilon_j.}
$$
The same bound holds for the absolute difference of the two averages
under any common initial distribution. For example, $g$ can be the
exact value of a short final block, with $n$ additional decisions
before it.

## What must be checked

Every state $s$ has a finite nonempty set of controls. Each control
selects a probability row over signed costs $d$ and successor states
$y$. Write $F_{s,u}(f)=\mathbb E_{s,u}[d+f(y)]$ and
$Tf(s)=\min_u F_{s,u}(f)$. The cost and successor can be dependent.
At every depth $j$ and state $s$, check both inequalities.

1. For **every** control $u$, require
   $F_{s,u}(A_j)\ge A_{j+1}(s)-\varepsilon_j$.
2. For **one** control $u$, require
   $F_{s,u}(A_j)\le A_{j+1}(s)+\varepsilon_j$.

Taking the minimum gives the residual bound. The upper witness can
vary with depth and state, and ties are harmless. Evaluating only
one proposed policy can miss a cheaper action and invalidate the
lower bound.

If $f\le h+e$ pointwise, the row masses give
$F_{s,u}(f)\le F_{s,u}(h)+e$. Taking minima preserves this order.
Exchanging the two inputs proves nonexpansiveness. Thus the next
error is at most the previous error plus the current residual.
Induction proves the displayed bound. Averaging uses only
nonnegative weights summing to one.

## Rare redraws and the final block

Take $r=c/N$, $n\le N$. An initial error at most $B r$ and residuals
at most $C r^2$ yield
$$
 \|T_r^n g-A_n\|_\infty
 \le B r+n C r^2
 \le \frac{B c+C c^2}{N}.
$$
If the constants work throughout a bounded interval of nonnegative
$c$, the bound vanishes uniformly there. The prefix length $n$ may
be $N-h$ when $h$ final epochs have already been solved. The
denominator in the redraw probability stays $N$.

For another use, let $f$ be a fixed trial table with
$\delta=\|T_r f-f\|_\infty$. Setting all $A_j=f$ and $g=f$ gives
$\|T_r^h f-f\|_\infty\le h\delta$. Therefore for $N\ge h$,
$$
 \|T_r^N 0-T_r^N f\|_\infty
 \le \|T_r^h 0-f\|_\infty+h\delta .
$$
This separates the cost of changing the terminal payment from
later approximation errors. The bound follows by applying
nonexpansiveness $N-h$ times and the triangle inequality.

## Exact arithmetic in Lean

[RareResidual.lean](../../lean/Sea/RareResidual.lean) uses the
[common row representation for `Row` and `score`](../../lean/Sea/BellmanDrift.lean) from
the [efficiency proof](../proofs/efficiency.md). Clear rational row
probabilities to nonnegative integer weights with common positive
mass $W$. Express signed stage costs in a common integer unit.
With a positive initial denominator $D$, the depth $j$ table has
denominator $D W^j$. The unnormalized backup scores a row by
$$
 \sum_i w_i\left(d_i D W^j+\widehat A_j(y_i)\right),
 \qquad \widehat A_j=D W^j A_j.
$$
The sum has denominator $D W^{j+1}$. Choose $D$ to clear the terminal
values, candidate tables and error allowances for the finite check.
A residual $\varepsilon_j$ thus uses numerator
$W^{j+1}(D\varepsilon_j)$. The factor $W$ in the numerator comparison
cancels upon normalization.

| Theorem in `Routing.RareResidual` | Guarantee |
|---|---|
| `certify`, `from_rows` | All lower comparisons and one upper witness imply the one-step and full-horizon bounds. |
| `nonexpansive`, `initial` | The backup and a common initial average preserve the normalized error bound. |
| `telescope`, `uniform` | Errors add for varying and for constant allowances. |
| `rare` | With $c=a/d$ and $D=L(dN)^2$, the final error numerator is at most $W^n L N(B\,a\,d+C a^2)$. |

Division by $D W^n$ gives $(B c+C c^2)/N$. Lean checks the integer inequalities
for supplied row bounds. Deriving those bounds for a particular
model and passing to an analytic limit are separate arguments.

## Connected nodes

- Uses [What one rare redraw can cost](../../anchors/rare.md)
- Uses [More deliveries with fewer attempts per delivery](../proofs/efficiency.md)
- Enables [A limiting crossover for every fixed vector of positive report ages](../proofs/rare-general.md)
- Enables [Which errors survive the rare-redraw limit?](../friction/rare.md)
- Enables [A finite error bound from all 1,470 action comparisons](../hybrid/rare.md)
- Enables [A limiting delivery and transmission region on finite networks](rate-general.md)
- [Research index](../../INDEX.md)
