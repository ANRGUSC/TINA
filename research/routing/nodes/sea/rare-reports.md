---
id: "sea-rare-reports"
title: "Propagating error through reports with vanishing probability"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["friction-rare", "proof-epoch-memory"]
enables: ["hybrid-rare", "oracle-rare-audit"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/RareReports.lean", "theorems": ["Routing.RareReports.dot_add", "Routing.RareReports.dot_scale", "Routing.RareReports.dot_upper", "Routing.RareReports.invariant", "Routing.RareReports.score_upper", "Routing.RareReports.propagate", "Routing.RareReports.averaged", "Routing.RareReports.iterate", "Routing.RareReports.roots", "Routing.RareReports.certificate", "Routing.RareReports.mass", "Routing.RareReports.components", "Routing.RareReports.report_invariant", "Routing.RareReports.flat_residual"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/rare_certificate.py", "command": "python scripts/experiments/rare_certificate.py", "last_exit_code": 0}]}
extension_hooks: ["H52"]
---

# Propagating error through reports with vanishing probability

The [delayed queue table](../proofs/epoch-memory.md) has 490 states
but only 64 possible report patterns. A command can change which
queue table follows a report. It leaves the weight of that report
unchanged. This allows one error bound per report and avoids division
by a [small report probability](../friction/rare.md).

## A bound that survives minimization

Write $q(s)$ for the report of state $s$. For control $a$ let
$F(s,a,t)$ be the next state on report $t$, with report label $t$.
Use a nonnegative matrix $H$ whose rows may have different sums.
For a signed stage charge $d_j$ set
$$
 B_{j,a}(v)(s)=d_j(s,a)+\sum_t H(q(s),t)v(F(s,a,t)).
$$
Let $U_{j+1}$ be the minimum of these scores at $U_j$. A trial
sequence $V_j$ has residual allowance $r_j(q)$ if at each state
$$
 \begin{aligned}
 B_{j,a}(V_j)(s)&\ge V_{j+1}(s)-r_j(q(s)) &&\text{for every action},\\
 B_{j,a}(V_j)(s)&\le V_{j+1}(s)+r_j(q(s)) &&\text{for at least one action}.
 \end{aligned}
$$
Suppose $|U_j(s)-V_j(s)|\le e_j(q(s))$. Each action score then
changes by at most $(H e_j)(q(s))$. Use the trial witness for the
upper bound on $U_{j+1}$ and an exact minimizing action for the
lower bound. The next error is covered by
$$
 e_{j+1}=H e_j+r_j .
$$
Different minimizing actions and ties cause no difficulty. The error
envelope can exceed the actual maximum within a report.

If $\alpha\ge0$ satisfies $\alpha H=\alpha$, then
$\alpha e_n=\alpha e_0+\sum_{j<n}\alpha r_j$. In particular for
one initial state $s_q$ of each report,
$$
 \left|\sum_q\alpha(q)\big(U_n(s_q)-V_n(s_q)\big)\right|
 \le B+nC
 \quad\text{if }\alpha e_0\le B,\quad \alpha r_j\le C.
$$
The same sum bounds the error using the maximum over states within
each report. A common pointwise bound on the residual is optional.

## Why the 64 reports have invariant weights

Use A as the high bit. The report $q=(z,u_{AB},v_A)$ records masks
at three successive dates, with only the indicated prefixes known.
For a successor $t=(u,v_{AB},m_A)$, each old mask $z$ permits exactly
one predecessor, since $u_{AB}$ and $v_A$ are prescribed by $t$.
All other entries in this column are zero. The compatible entry is
$$
 H(q,t)=(1-r)\mathbf1_{z=u}+r\,w_u/32
$$
where $w=(1,5,5,5,5,5,5,1)$. Set $\alpha(q)=w_z/32$. Summing the
copy part over predecessors gives $(1-r)w_u/32$, and the redraw part
gives $r w_u/32$. Thus $\alpha H=\alpha$. Each $z$ admits eight
partial reports, so $\sum_q\alpha(q)=8$. A uniform pointwise
allowance $\varepsilon$ therefore costs $8\varepsilon$ per step.
The factor eight is unnecessary when $C$ already bounds the weighted
sum of the report allowances.

## What Lean checks

[RareReports.lean](../../lean/Sea/RareReports.lean) represents $H$
by integer weights $D H$ and uses depth-$j$ numerators with factor
$D^j$ after a common initial scaling. The stage charge has the scale
of the next vector. In `Check`, a residual $r_j$ is multiplied by
$D^{j+1}$. Theorems `propagate` and `iterate` give the report
envelope. Theorem `certificate` combines the row checks, iteration
and averaging at the initial states.

For copy and redraw weights $k,\ell$, the calendar uses
$D=32(k+\ell)$ and integer initial weights $32\alpha$. Theorems
`components` and `report_invariant` verify all 64 columns separately
for the copy and redraw parts and combine them for arbitrary weights.
Theorem `flat_residual` checks the mass factor. Divide the final
weighted numerator by $32 D^n$ and the initial scale, taking $D>0$.

The [action certificate](../../scripts/experiments/rare_certificate.py)
checks how the 490 states project to these reports and bounds the
Taylor remainders. The formal argument handles the algebra of
propagating supplied bounds. For the exponential trial functions
the displayed inequalities apply over the reals by the same
finite sums, order comparisons and additions.

## Connected nodes

- Uses [Which errors survive the rare-redraw limit?](../friction/rare.md)
- Uses [A finite controller can need arbitrarily old reports](../proofs/epoch-memory.md)
- Enables [A finite error bound from all 1,470 action comparisons](../hybrid/rare.md)
- Enables [Independent replay and proof boundaries for the fifth cycle](../oracles/rare-audit.md)
- [Research index](../../INDEX.md)
