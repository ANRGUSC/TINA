---
id: "proof-polynomial"
title: "Certifying a policy comparison on a whole interval"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-decisions", "direct-relay-hold"]
enables: ["proof-persistence", "audit-controller"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/PolynomialDecision.lean", "theorems": ["Routing.Polynomial.Tree.minimizes", "Routing.Polynomial.Tree.coefficient_min", "Routing.Polynomial.Tree.evaluate", "Routing.Polynomial.Tree.attain", "Routing.Polynomial.Tree.bounds", "Routing.Polynomial.Tree.positive", "Routing.Polynomial.Tree.negative", "Routing.Polynomial.Tree.exact_row", "Routing.Polynomial.Tree.decreasing", "Routing.Polynomial.Tree.single_crossing", "Routing.Polynomial.Tree.bracket", "Routing.Polynomial.strictly_decreasing", "Routing.Polynomial.left_half", "Routing.Polynomial.right_half"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/Persistence.lean", "theorems": ["ControllerExamples.Persistence.fourth_power", "ControllerExamples.Persistence.drops_decreasing", "ControllerExamples.Persistence.ratio_floor_decreasing", "ControllerExamples.Persistence.ratio_rule_decreasing", "ControllerExamples.Persistence.fraction_iff", "ControllerExamples.Persistence.negative_after", "ControllerExamples.Persistence.single_zero", "ControllerExamples.Persistence.bracket_signs", "ControllerExamples.Persistence.bracket_zero", "ControllerExamples.Persistence.drops_bracket", "ControllerExamples.Persistence.ratio_floor_bracket", "ControllerExamples.Persistence.ratio_rule_bracket", "ControllerExamples.Persistence.decimal_brackets"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/persistence.py", "command": "python scripts/experiments/persistence.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Certifying a policy comparison on a whole interval

A fixed routing policy has polynomial expected cost when the law of the traces is polynomial in a parameter. An optimal policy can change with the parameter. To certify an interval, keep the polynomial for each decision in the policy tree and use two different bounds.

## What is being minimized?

Use the local coordinate $t=(p-l)/(r-l)$ on a piece $[l,r]$. A row $a_0,\ldots,a_n$ represents the Bernstein polynomial

$$B_a(t)=\sum_{k=0}^n \binom{n}{k}a_k t^k(1-t)^{n-k}.$$

The entries may have either sign. For the two-epoch example, the four copy-or-redraw transitions give degree four. Comparing to a reference ratio with an affine numerator and denominator can raise the degree to five. If a raw expansion omits the binomial factors, multiplying its $k$th coefficient by $k!(n-k)!$ represents the polynomial scaled by $n!$. All policies use the same positive scale.

Let $h$ index the histories at the first choice, $i$ the initial action, $u$ a later report update and $j$ the second action. Let $a_{hiuj,k}$ be coefficient $k$ of the cost already pooled over compatible worlds. Let $b_k$ be the policy-independent offset. Compute

$$L_k=b_k+\sum_h\min_i\sum_u\min_j a_{hiuj,k}.$$

The same first action must serve every update in its branch. The second action can use that update. Each $L_k$ is attainable separately, but the attaining policies can differ across $k$. For the upper row $U$, price **one feasible policy** across all coefficients. Minimizing the sum of coefficients at each decision is one way to find a witness.

Every policy row $a^\pi$ satisfies $L_k\le a^\pi_k$. Evaluation preserves this order since the Bernstein weights are nonnegative. Thus

$$B_L(t)\le\min_\pi B_{a^\pi}(t)\le B_U(t).$$

- If $L$ is nonnegative with both endpoint entries strictly positive, the optimum is positive throughout the closed piece.
- If $U$ is nonpositive with both endpoint entries strictly negative, the optimum is negative throughout.
- If $L=U$ entry by entry, a single policy attains the optimum for the entire piece. With $L_0>0>L_n$ and strictly decreasing entries, there is exactly one crossing.

## Arithmetic and scope of the proof

For $t=y/(x+y)$ and nonnegative integers $x,y$ with positive sum, evaluate the row by replacing adjacent entries $a_i,a_{i+1}$ with $x a_i+y a_{i+1}$ until one entry remains. The result is $(x+y)^n B_a(t)$. At a midpoint split the adjacent sums after $k$ rounds supply the outer entries for the two new rows, each multiplied by $2^{n-k}$. The resulting rows evaluate on the left and right halves with the same extra scale $2^n$. Split the **leaf rows and offset** before minimizing again.

[PolynomialDecision.lean](../../lean/Sea/PolynomialDecision.lean) proves the two-stage minimization, evaluation, bounds, endpoint tests, matching-policy certificate and both subdivision identities for integer inputs in `Routing.Polynomial`. Strict decrease follows by moving weight from a larger entry to its smaller neighbor. The proof compares arbitrary rational points by clearing their possibly different denominators. See `Tree.minimizes`, `Tree.coefficient_min`, `Tree.bounds`, `Tree.positive`, `Tree.negative`, `Tree.exact_row`, `Tree.bracket`, `Tree.decreasing`, `Tree.single_crossing`, `left_half` and `right_half`.

For real parameters the polynomial bounds follow from the same nonnegative weights. On a matching piece, the derivative is the degree times the Bernstein polynomial of adjacent differences $L_{k+1}-L_k$ of degree one less. Strictly negative differences give a strictly negative derivative. Opposite endpoint signs and continuity then give the unique real root. This real-variable step is a mathematical argument outside Lean.

[The interval calculation](../../scripts/experiments/persistence.py) generates the three-relay coefficient tables, checks the witnesses and signs for each piece, converts each crossing polynomial to powers of the original parameter and evaluates the root brackets with exact fractions. Those instance-specific computations remain in Python.

## Integer checks for three persistence thresholds

The policy calculation supplies the following polynomials on the indicated intervals. Each has positive sign at the left end and negative sign at the right end of its much narrower decimal bracket.

| Comparison | Interval supplied by the optimizer | Open bracket |
|---|---:|---:|
| Drops | $[1/2,1]$ | $(0.9459123,0.9459124)$ |
| Pooled cost against the queue optimum | $[5/8,3/4]$ | $(0.6709236,0.6709237)$ |
| Pooled cost against the differential rule | $[7/16,1/2]$ | $(0.4446437,0.4446438)$ |

$$
\begin{aligned}
D(p)&=371631-212990p-167144p^2-25842p^3+1577p^4,\\
F(p)&=4782-4267p-3816p^2-667p^3,\\
R(p)&=4112499-5962587p-6721773p^2-1473985p^3-70250p^4.
\end{aligned}
$$

For $0\le x<y\le1$, factor $y^4-x^4=(y-x)(y^3+y^2x+yx^2+x^3)\le4(y-x)$. Thus $D(y)-D(x)\le-(212990-6308)(y-x)<0$. The other polynomials have only negative nonconstant coefficients. All three strictly decrease on the unit interval. Continuity gives exactly one real zero in each bracket.

[Persistence.lean](../../lean/Causeway/Persistence.lean) proves the rational comparisons by evaluating $n^rP(x/n)$ as an integer for each degree $r$. In `ControllerExamples.Persistence`, `drops_decreasing`, `ratio_floor_decreasing`, `ratio_rule_decreasing` and `fraction_iff` cover different denominators. `negative_after`, `single_zero`, `bracket_signs` and `bracket_zero` certify persistence of the negative sign, uniqueness and confinement for rational inputs. `decimal_brackets` checks the table. `drops_bracket`, `ratio_floor_bracket` and `ratio_rule_bracket` also check the exact adjacent dyadic endpoints from the policy calculation.

| Polynomial | Lower numerator $a$ | Denominator $d$ | Upper numerator |
|---|---:|---:|---:|
| $D$ | 2080083272838 | $2^{41}$ | $a+1$ |
| $F$ | 5901507150968 | $2^{43}$ | $a+1$ |
| $R$ | 7822255229096 | $2^{44}$ | $a+1$ |

The integer proof takes the coefficients as inputs. The separate Python dynamic program bounds the optimized comparisons, recovers their polynomials on the indicated intervals and checks the signs elsewhere. The real continuity step above is analytic.

## Connected nodes

- Uses [What is a complete transcript worth?](../sea/decisions.md)
- Uses [A change in the ranking on three relay paths](../direct/relay-hold.md)
- Enables [Three sharp crossings on the same three-relay graph](persistence.md)
- Enables [Independent checks of mixed reporting and reconfiguration](../oracles/controller-audit.md)
- [Research index](../../INDEX.md)
