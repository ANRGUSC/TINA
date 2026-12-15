---
id: "sea-spare-allocation"
title: "Repairing the rows and allocating the last tests"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-spare-count", "hybrid-spare-silent"]
enables: ["proof-spare-biased"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/SpareAllocation.lean", "theorems": ["Routing.SpareAllocation.row", "Routing.SpareAllocation.repair", "Routing.SpareAllocation.accumulate", "Routing.SpareAllocation.average", "Routing.SpareAllocation.topUp", "Routing.SpareAllocation.adjust", "Routing.SpareAllocation.prefixes", "Routing.SpareAllocation.increments", "Routing.SpareAllocation.dominates", "Routing.SpareAllocation.marginal", "Routing.SpareAllocation.chunk", "Routing.SpareAllocation.priced", "Routing.SpareAllocation.allocation"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["H68"]
---

# Repairing the rows and allocating the last tests

The circuit has rank $m\ge 1$ and each exit works with probability
$0<s<1$. Write $q=1-s$, $g=q^{m+1}$, $h=s^{m+1}$,
$k=b-1$ and $K=kh-1>0$. Index the observed auxiliary masks by $z$.
For one concrete mask put $\mu=\Pr(z)>0$. Expectations below average
over $z$. On a redraw, **that same mask** reappears with probability $\mu$,
even if several masks of equal probability are grouped for calculation.

## Removing the omission errors

Put $C_i=\binom mi$ and $p_i=C_iq^is^{m-i}$ for $0\le i\le m$.
For $1\le i\le m$ put $a_i=sp_i/C_i$ and $\nu_i=qp_{i-1}/C_i$. Then
$a_i+\nu_i\le1-g-h$, since $C_i(a_i+\nu_i)$ is the probability of
exactly $i$ failures among $m+1$ exits. The inputs to the repair are
probabilities $t_i(z)$ in $[0,1]$ satisfying
$$
 (1-\mu a_i)t_i(z)\ge D+\mu\nu_i t_{i-1}(z)-\mu e_i(z)/(kC_i),
 \qquad t_0(z)\ge D,\qquad D=g\,\mathbb E t_m(z).
$$
Here $e_i(z)/C_i\le e(z)$ and $e=\mathbb E e(z)$. Write
$\tau=\mathbb E t_0(z)+e/K$, $\delta=\tau-D$. This argument treats
$\tau\le g$, so $0\le e\le K\delta$.

Within each mask, suppress $z$ and set
$$
 c_i=\frac1{1-\mu a_i},\quad \beta_i=\mu\nu_i c_i,
 \qquad y_0=\tau,\qquad y_i=\max(t_i,c_i\tau+\beta_i y_{i-1}).
$$
Since $1-\mu a_i\ge\mu\nu_i+g+h$, the update maps probabilities
to probabilities. With $Z(z)=(\delta+\mu e(z)/k)/(g+h)$ we have
$y_0-t_0\le\delta\le Z(z)$. At any later row where the maximum
increases $t_i$, subtraction gives
$$
 (1-\mu a_i)(y_i-t_i)\le\delta+\mu\nu_i Z(z)+\mu e(z)/k
 \le(1-\mu a_i)Z(z).
$$
Thus every positive row increases by at most $Z(z)$. Moreover,
$$
 \mathbb E Z\le\frac{\delta+e/k}{g+h}
 \le\frac{(1+h)\delta}{g+h}\le\frac{\delta}{g}.
$$
Consequently $\mathbb E y_m\le\tau/g\le1$. Increase the terminal
entries toward one by a common fraction until the mean equals $\tau/g$.
If the target is already attained, leave them unchanged. This preserves
every lower bound. The weighted objective $\sum_i p_i\mathbb E t_i$
can only increase, since the mean of row zero has also increased or
stayed fixed.

## Why independent increments suffice

Fix $\tau$. In each mask let $l_0=\tau$ and
$l_i=c_i\tau+\beta_i l_{i-1}$ be the least feasible entries.
Put $w_m=1$, $w_{i-1}=\beta_i w_i$. Transform any repaired row to
$x_i=w_i(y_i-l_i)$. Its constraints become
$$
 x_0=0,\quad x_{i-1}\le x_i\le d_i,\qquad
 d_0=0,\quad d_i=w_i(1-l_i)\quad(i\ge1).
$$
The caps increase. For $i\ge2$ the cap difference is
$w_i(1-c_i\tau-\beta_i)>0$. At $i=1$, $l_1<1$ by the same strict
slack. The terminal requirement is
$\mathbb E x_m=\tau/g-\mathbb E l_m$.

At fixed $x_m$, replacing $x_i$ by $\min(d_i,x_m)$ dominates every
entry of the row and preserves its terminal value. These prefixes
have increments between zero and $d_i-d_{i-1}$. Conversely **any**
increments in those intervals produce feasible prefixes. Thus it
suffices to assign mass $u_{zi}=\mu(x_i-x_{i-1})$ up to the individual
caps $\mu(d_i-d_{i-1})$. Expanding the objective gives
$$
 \sum_i p_i\mathbb E y_i
 =\sum_i p_i\mathbb E l_i+\sum_{z,i}R_{zi}u_{zi},
 \qquad R_{zi}=\sum_{j=i}^m p_j/w_j.
$$
Fill in decreasing order of $R_{zi}$. For a common cutoff price $P$,
a filled allocation $u$ maximizes $(R_{zi}-P)u_{zi}$ separately on
each interval. Summing and cancelling the equal total mass proves
optimality. Ties can split mass arbitrarily. Within each mask the gains
strictly decrease with $i$, so full increments form an initial segment.

## Formal scope

[SpareAllocation.lean](../../lean/Sea/SpareAllocation.lean) checks
finite arithmetic with cleared denominators. The coefficient unit is
$W$, the probability unit $M$. In the file $G/W=g$, $H/W=h$,
$C/W=1-\mu a_i$, $V/W=\mu\nu_i$ and $T/M=\tau$. The symbol $E$
in a row represents $WM\mu e(z)$. Theorems `row` and `repair` propagate
the maximum and its error bound. Theorems `accumulate`, `average`,
`topUp` and `adjust` prove the weighted bound and construct an exact
terminal adjustment with a common denominator.

Theorems `prefixes`, `increments` and `dominates` check the two cap
arguments and objective comparison. Theorem `marginal` sums the
gain identity. Theorems `chunk`, `priced` and `allocation` verify
optimality for any feasible allocation at a common cutoff. The
probabilistic row constraints are inputs. The variable change, the
construction of a cutoff by sorting and the link to policies are
mathematical arguments outside this Lean file.

## Connected nodes

- Uses [What a relay test costs when only one label can be spared](../proofs/spare-count.md)
- Uses [A hidden redraw can force the last test](../hybrid/spare-silent.md)
- Enables [Exact price on every bipartite graph with one spare relay](../proofs/spare-biased.md)
- [Research index](../../INDEX.md)
