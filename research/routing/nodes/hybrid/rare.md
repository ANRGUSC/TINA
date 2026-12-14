---
id: "hybrid-rare"
title: "A finite error bound from all 1,470 action comparisons"
state: "S6"
track: "hybrid"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-rare-reports", "friction-rare", "sea-rare-residual", "proof-epoch-memory", "proof-rare-held", "oracle-rare"]
enables: ["hybrid-bracket", "proof-stability", "causeway-rare", "oracle-rare-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/rare_certificate.py", "command": "python scripts/experiments/rare_certificate.py", "last_exit_code": 0}]}
extension_hooks: []
---

# A finite error bound from all 1,470 action comparisons

Let $R_E(p)$ denote the minimum expected number of lost offers for
a controller with the full report history at ages $(1,2,3)$, under
the [three-slot rules](../proofs/segments.md). For $E\ge5$,
$0\le c\le1/4$ and $r=c/E$ we obtain

$$
\boxed{\left| R_E(1-r)-3E/32-R(c)\right|
 \le \tfrac32 r+(14E+21)r^2.}
$$

The function here is

$$
\begin{aligned}
32R(c)={}&12+\frac{184469}{2992}c+\frac{55}{27}(1-e^{-27c/32})\\
&-\frac{570}{121}(1-e^{-11c/16})-\frac{345}{289}(1-e^{-17c/32}).
\end{aligned}
$$

This is an independent derivation of the
[28-state response calculation](../proofs/rare-held.md).
The proof checks every competitor, including actions at improbable
reports. It does not require a single policy optimal at all horizons.

## A Bellman operator with no division by report probabilities

Use $y=r/32$ and $x=ny$ for $n$ remaining epochs. Thus $y\le1/640$
and $0\le x\le1/128$. Let $z,u,v,m$ be the masks dated $t-3,t-2,t-1,t$.
The reports available just before the command are summarized by
$q=(z,u_{AB},v_A)$. Set

$$
K(z,u)=\mathbf1_{z=u}+y(w_u-32\mathbf1_{z=u}),\qquad
M(q)=\sum_{u,v\text{ compatible}}K(z,u)K(u,v).
$$

Here $w$ is one at empty and full masks and five otherwise. The
[queue table](../proofs/epoch-memory.md) retains the installed lane
and a queue vector for each possible choice of the three hidden bits
$u_C,v_B,v_C$. This gives 490 states including every root and every
successor, even after deviations. The script uses A as the high bit.
Take the conditional expected remaining cost multiplied by $M(q)$,
subtracting three losses on each empty mask before taking expectations.
For zero remaining epochs set $V_0=0$. For $n+1$ epochs,

$$
 V_{n+1}(s)=(T_yV_n)(s)=\min_a\{ C_a(s,y)+(P_a+yD_a)V_n(s)\}.
$$

In this notation the matrix term is the row at $s$ applied to the
whole column $V_n$. The cubic $C_a=C_0+yC_1+y^2 C_2+y^3 C_3$ is
the centered stage loss summed over compatible $u,v,m$ with weights
$K(z,u)K(u,v)K(v,m)$. To build the linear row, branch over
$u_C,v_B,m_A$, update all queues by slot replay and use weight $K(z,u)$.
Indeed each successor already includes its own sum over $v_C,m_B,m_C$.
For $y>0$ this is exactly the conditional recursion after cancelling
$M(q)$. Continuity gives its initial expectation at $y=0$ as well.

For a column $h$ let

$$
 \|h\|_*=\sum_q \mu(z)\max_{s\text{ reporting }q}|h(s)|,
 \qquad \mu(z)=w_z/32.
$$

Initial averaging is $\alpha h=\sum_q\mu(z) h(s_q)$ with the empty
queue table and A installed at each root $s_q$. Its absolute value
is at most $\|h\|_*$. Raw rows need not sum to one, but every command
induces the same row on reports. For each successor report
$(u,v_{AB},m_A)$ and each $z$ there is exactly one predecessor report
$(z,u_{AB},v_A)$ and one report branch with that successor. Its weight
is $K(z,u)$, and $\sum_z\mu(z)K(z,u)=\mu(u)$. Taking a maximum over
states within each report and then summing proves

$$
 \|T_y h-T_y h'\|_*\le\|h-h'\|_* .
$$

The [report-weighted bound](../sea/rare-reports.md) formalizes this transport
calculation after clearing denominators. This is why the [rare-report multiplier](../friction/rare.md) can
stay in the calculation all the way to the initial expectation.

## A checkable trial column

Use $A(x)=f(x)+y g(x)$. Each entry of $f,g$ is a linear combination of

$$
 1,\ e^{-17x},\ e^{-22x},\ e^{-26x},\ e^{-27x},\
 e^{-31x},\ e^{-32x},\ x,\ xe^{-27x}.
$$

[rare_certificate.py](../../scripts/experiments/rare_certificate.py)
is the complete rational certificate. Its `candidate` procedure
constructs the nine initial derivatives for each column, then solves
a nonsingular nine-by-nine rational system. The coefficients are
candidates until checked. For reproducibility, the chosen actions
appear as 490 port indices in the order of the
[state generator](../../scripts/experiments/epoch_memory.py).
At zero redraw there are 420 inconsistent report states. The
remaining 70 have one consistent successor per chosen action.
Following those successors ends at 28 fixed states. This structure
lets the constructor set $g=0$ on the fixed states and recover the
other entries by substitution. Nothing about the search for these
actions or the choice of basis enters the inequalities below.

Write primes for differentiation in $x$. For each state and action,
form the exact coefficients of the first two gap terms

$$
 L=C_0+P_a f-f,\qquad
 H=C_1+D_a f+P_a g-g-f'.
$$

The script proves $L+yH\ge0$ throughout the rectangle. In every state
the listed action has both coefficient vectors exactly zero.

| Test | Number of state-action pairs |
|---|---:|
| $L,H$ identically zero | 818 |
| Both nonnegative on the interval, at least one nonzero | 544 |
| $\inf L>0$ and $\inf L+(1/640)\inf H\ge0$ | 108 |

For a nonzero exponential polynomial the script factors out its
vanishing power at zero and bounds each remaining Taylor term by
its range on the interval. It retains powers through degree 12 before
factoring. The error for $x^b e^{-ax}$ is bounded by
$x^{13}a^{13-b}/(13-b)!$ since $ax\le1/4$. Exact equality uses
coefficient comparison. Closedness of this basis under differentiation
also allows the same checks on derivatives.

## Accumulating the error

All bounds below use the same report norm. For action-dependent
columns take the pointwise maximum across actions first. For
$x+y\le1/128$, the gap between the action score at $A(x)$ and
$A(x+y)$ equals $L+yH$ plus an error of absolute value at most

$$
 y^2\left(
 |C_2+D_a g-\tfrac12 f''-g'|
 +\frac1{640}\left(|C_3|+\tfrac16\sup|f'''|+\tfrac12\sup|g''|\right)
 \right).
$$

Each supremum is over the same $x$ interval. The script bounds the
norm of the parentheses by $14\cdot32^2$. Using the lower bounds for
all actions and equality for the witness gives
$\|T_y A(x)-A(x+y)\|_*\le14r^2$.

Run the first five backups from zero. Start
$b_0=h_0=0$ and take the lexicographic minimum in each state of

$$
 (C_0+P_a b_n,\ C_1+D_a b_n+P_a h_n)
$$

to obtain $(b_{n+1},h_{n+1})$. The minimizer also minimizes the
affine score at $y=1/640$, as checked for each of these five steps.
It therefore minimizes throughout. Each step adds at most $y^2$
times the norm of $\max_a(|C_2+D_a h_n|+|C_3|/640)$ to the error.
Call the sum of these five norms $J$. The exact checks give

$$
\begin{aligned}
 b_5&=f(0),\\
 J+\big\|\tfrac{25}2\sup|f''|+5\sup|g'|\big\|_*&<91\cdot32^2,\\
 \|h_5-5f'(0)-g(0)\|_*+\sup_x|\alpha g(x)|&<\tfrac32\cdot32.
\end{aligned}
$$

Taylor's inequality at $5y$ now bounds the cost of starting the
comparison, including the final averaging correction, by
$91r^2+3r/2$. Nonexpansiveness adds at most $(E-5)14r^2$. Finally,
the exact coefficient vector of $32\alpha f$ gives the formula
displayed above at $x=c/32$. This proves the finite bound using only
the finite Bellman recursion, Taylor's inequality and the rational
checks. The calculus and the interpretation of the script are
mathematical arguments outside Lean.

## Connected nodes

- Uses [Propagating error through reports with vanishing probability](../sea/rare-reports.md)
- Uses [Which errors survive the rare-redraw limit?](../friction/rare.md)
- Uses [From Bellman residuals to a uniform horizon error](../sea/rare-residual.md)
- Uses [A finite controller can need arbitrarily old reports](../proofs/epoch-memory.md)
- Uses [An optimal response to isolated redraws at ages one, two and three](../proofs/rare-held.md)
- Uses [Finite brackets through 1,600 epochs and a hidden-date test](../oracles/rare.md)
- Enables [A certified interval for the scaled crossing](bracket.md)
- Enables [The held route wins more often even when recency loses fewer offers](../proofs/stability.md)
- Enables [When can a local sender lose more often and still deliver more?](../../causeways/rare.md)
- Enables [Independent replay and proof boundaries for the fifth cycle](../oracles/rare-audit.md)
- [Research index](../../INDEX.md)
