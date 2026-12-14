---
id: "hybrid-bracket"
title: "A certified interval for the scaled crossing"
state: "S7"
track: "hybrid"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["hybrid-rare", "proof-rare-general", "proof-rare-local", "proof-rare-held", "oracle-rare", "proof-segments"]
enables: ["proof-stability", "causeway-rare", "oracle-rare-audit"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Hybrid/RareBracket.lean", "theorems": ["Routing.RareBracket.coefficients", "Routing.RareBracket.common_scale", "Routing.RareBracket.expand", "Routing.RareBracket.scale_pos", "Routing.RareBracket.feasible", "Routing.RareBracket.endpoints", "Routing.RareBracket.rescale", "Routing.RareBracket.monotone", "Routing.RareBracket.squeeze", "Routing.RareBracket.separation", "Routing.RareBracket.margins", "Routing.RareBracket.strict_signs", "Routing.RareBracket.eighth_bounds", "Routing.RareBracket.eighth_test", "Routing.RareBracket.slope_floor", "Routing.RareBracket.error_constant", "Routing.RareBracket.crossing"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/rare_crossing.py", "command": "python scripts/experiments/rare_crossing.py", "last_exit_code": 0}]}
extension_hooks: []
---

# A certified interval for the scaled crossing

For report ages $(1,2,3)$ put $P=10^{20}$ and $v=11517031396631258842$.
The limiting crossing satisfies
$$
 \frac vP<c_*<\frac{v+1}P.
$$
The [held](../proofs/rare-held.md) and [queue](../proofs/rare-local.md)
limits give, with $e_k=\exp(-kc/32)$,
$$
 \begin{aligned}
 G(c)&=32(R(c)-Q(c))\\
 &=-5+\frac{1531671}{32912}c+\frac{55}{27}(1-e_{27})
 -\frac{345}{289}(1-e_{17})\\
 &\qquad-\frac{8495}{1331}(1-e_{22})+\frac{75}{968}c e_{22}.
 \end{aligned}
$$

## Exact endpoint comparisons

At $c=u/P$ use $b=32P$, $D_n=n!b^n$ and
$$
 A_0=1,\qquad A_{n+1}=(n+1)b A_n+(-ku)^{n+1}.
$$
Dividing by $D_{n+1}$ shows that $A_n/D_n$ is the Taylor sum for
$e_k$ through degree $n$. On $0\le c\le1/4$ the terms alternate and
decrease in magnitude since $kc/32\le27/128$. Thus
$$
 \frac{14b A_{13}}{D_{14}}\le e_k\le\frac{A_{14}}{D_{14}} .
$$
To minimize $G$ take the upper endpoint for $e_{27}$ and the lower
endpoints for $e_{17},e_{22}$. Reverse all choices to maximize it.

| Argument | Strict lower bound on $G$ | Strict upper bound on $G$ |
|---:|---:|---:|
| $v/P$ | $-14/P$ | $-13/P$ |
| $(v+1)/P$ | $29/P$ | $30/P$ |
| $1/8$ | $42/100$ | $43/100$ |

[RareBracket.lean](../../lean/Hybrid/RareBracket.lean) clears the
coefficient denominators with $M=166172688$. Its `endpoints` and
`eighth_bounds` check the table at the extreme choices by exact
integer arithmetic on denominator $MPD_{14}$. Theorems `squeeze`,
`strict_signs` and `eighth_test` propagate the inequalities to
arbitrary rational inputs in the indicated intervals. The real case
uses the same coefficient signs and the alternating-series bound
above. The analytic enclosure is separate from the kernel checks.

## Slope and finite horizons

For $0\le c\le1/4$, $e_{27}\ge1-27/128$, $e_{17},e_{22}\le1$,
and $(1-22c/32)e_{22}\ge0$. Differentiation and these four bounds give
$$
 G'(c)\ge
 \frac{1531671}{32912}+\frac{55}{32}\frac{101}{128}
 -\frac{345}{544}-\frac{8495}{1936}
 =\frac{21248283}{495616}>42 .
$$
This proves uniqueness in the interval as well as strict separation.

Write $G_E(c)=32(R_E(1-c/E)-Q_E(1-c/E))$. Combining the [held
finite error](rare.md) $\tfrac32r+(14E+21)r^2$ in drops and the centered queue
bound $139r/8$ in units of $1/32$, where $r=c/E$, gives for $E\ge40$
and $0\le c\le1/8$
$$
 |G_E(c)-G(c)|\le
 \frac{(48+139/8)c+(448+672/E)c^2}{E}
 \le\frac{4939}{320E}<\frac{42\cdot3}{8E}.
$$
In particular $G_E(1/8)>42/100-4939/12800>0$. By the
[single crossing](../proofs/segments.md), $c_E=E(1-p_E)<1/8$.
At $c_E$ the finite gap vanishes. The mean value theorem gives
$42|c_E-c_*|\le |G(c_E)|$, hence
$$
 |c_E-c_*|<\frac{3}{8E}.
$$
The Lean theorems `slope_floor`, `error_constant` and `crossing`
check these arithmetic implications after clearing denominators.
They take the derivative estimates, finite error and increase over
the distance to the root as inputs. The controller bounds and real
calculus are supplied separately.

## Completing the short horizons

For $4\le E\le39$ the [independent finite solver](../oracles/rare.md)
checks $c_E<1/8$ and $|c_E-0.11517|<1/(20E)$. The limiting bracket
gives $|c_*-0.11517|<10^{-6}$. Therefore the same two conclusions,
$c_E<1/8$ and $|c_E-c_*|<3/(8E)$, hold **for every $E\ge4$**.
In terms of the redraw probability,

$$
 \left| (1-p_E)-\frac{c_*}{E}\right|<\frac{3}{8E^2}.
$$

[rare_crossing.py](../../scripts/experiments/rare_crossing.py) locates
the decimal cell by rational bisection using the two limiting formulas,
rechecks its endpoints with degrees 13 and 14, and verifies the constants
in the error estimate. Using only the slope of the gap at zero would
predict $80/693$, strictly above the true limit.

## Connected nodes

- Uses [A finite error bound from all 1,470 action comparisons](rare.md)
- Uses [A limiting crossover for every fixed vector of positive report ages](../proofs/rare-general.md)
- Uses [Exact queue loss and its limit under rare redraws](../proofs/rare-local.md)
- Uses [An optimal response to isolated redraws at ages one, two and three](../proofs/rare-held.md)
- Uses [Finite brackets through 1,600 epochs and a hidden-date test](../oracles/rare.md)
- Uses [One crossing at every horizon of at least two epochs](../proofs/segments.md)
- Enables [The held route wins more often even when recency loses fewer offers](../proofs/stability.md)
- Enables [When can a local sender lose more often and still deliver more?](../../causeways/rare.md)
- Enables [Independent replay and proof boundaries for the fifth cycle](../oracles/rare-audit.md)
- [Research index](../../INDEX.md)
