---
id: "proof-age-structure"
title: "When dated reports determine capacity"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-multi-mixed", "proof-matching-held", "oracle-age-census", "oracle-age-literature"]
enables: ["friction-age-history", "sea-age-rank", "proof-age-payoff", "proof-age-series", "proof-age-refresh", "direct-tree-hard"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_structure.py", "command": "python scripts/experiments/age_structure.py", "last_exit_code": 0}]}
extension_hooks: []
---

# When dated reports determine capacity

**Two tests answer different questions.** For any finite deletion-closed family, delay costs throughput exactly when two stale labels interact in the rank function. To compute the amount of loss, the controller can sometimes do better by remembering changes between reports. Matroids admit a simpler rule. The latest reports alone suffice, and the interaction test reduces to a shared circuit.

## What is being scheduled

On labels $N=\{1,\ldots,d\}$ choose a set $A$ from a nonempty hereditary family $\mathcal I$. Every subset of an allowed set is allowed. Write

$$
 R(D)=\max_{A\in\mathcal I}|A\cap D|,\qquad M=R(N),\qquad Y=\mathbb E R(X).
$$

The current live set $X$ has product law $\mu$ with live probability $0<s<1$ and $q=1-s$. Each epoch independently redraws the whole set with probability $0<r<1$, otherwise copying it. The process starts in stationarity. The held controller receives label $i$'s bit with a fixed integer delay $a_i$ every epoch. It remembers its reports, commands and independent coins. It receives no other feedback. Use stationary monitoring, allowing pretraffic observations. In the main model $a_i>0$. Zero is also allowed for the opportunity calculation.

One action lasts the entire epoch. Its **live opportunities per slot** are $|A\cap X|$. Thus $Y$ is the optimum with current observation. In the [two-hop model](matching-held.md) the set specifies simultaneous first-hop offers. The sources are saturated, changes are free, buffers hold one, and all residents retry after admissions in each of $b\ge2$ slots. Exits do not contend with these offers. Count final successful drains.

In any stretch between redraws a dead label admits at most once. A live label loses at most its first offer to an old resident. Admissions equal deliveries including recovery, so **uniformly over policies** the absolute rate error from counting opportunities is at most $d[1+(E-1)r]/(bE)$ over $E$ epochs. This separates the exact fixed-clock opportunity formulas below from limiting delivery claims. A queue sender seeing all occupancies each slot can attain $Y$ in the limit. Every $m$ epochs test each usable singleton once in consecutive slots and note its occupancy immediately afterwards. This reveals that slot's bit even if the buffer started full. Use a maximum set on the observed live labels until the next scan. For fixed $d,b$, the fraction lost to scanning, incomplete blocks or a redraw in a block is $O(1/m+m/E+mr)$. Take $m\to\infty$ and $mr\to0$ as $r\to0$, $Er\to\infty$.

## History filter

Reorder labels so $a_1\le\cdots\le a_d$, put $a_0=0$, and let $F_k=\{1,\ldots,k\}$. Let $W_i$ be the latest bit reported on label $i$. Identify bit vectors with their live subsets when taking intersections. Even conditional on the redraw dates, $W$ has law $\mu$. Each label uses one sample and the samples on distinct labels are independent, including when drawn on the same date.

Let $Z_i$ be the posterior probability, given **all** reports, of no redraw since the date of $W_i$. With $Z_0=1$ and $Z_{d+1}=0$, the current mask has this mixture law.

* With weight $Z_k-Z_{k+1}$ use $W$ on $F_k$ and draw the remaining labels afresh from their product law, for $0\le k\le d$.

Indeed the no-redraw events are nested. Given every redraw date, the latest draw fixed the first $k$ labels to their reports, and its other coordinates have never been observed. All dates with the same $k$ therefore give the same conditional law. In particular the current marginals are $s+(W_i-s)Z_i$. The mixture need not have independent coordinates.

Here is a finite computation of the joint law of $W,Z$. Use time zero for the present. In the gap from $-a_{k+1}$ to $-a_k$ only the younger prefix $F_k$ is observed at both ends of every step. Set

$$
 g_k=a_{k+1}-a_k,\quad p_k=\mu_{F_k}(W_{F_k}),\quad
 c_k=(1-r)^{g_k},\quad u_k=(1-r+rp_k)^{g_k}.
$$

$\mu_{F_k}$ denotes the marginal law. In particular $p_0=1$. Work backwards from the present. Until the first visible change, the chance of an unchanged prefix throughout gap $k$, conditional on $W$ and all younger gaps being quiet, is $u_k$. In that case multiply the previous survival by $c_k/u_k$. A visible change sets this and all older survivals to zero.

For justification, the stationary reverse transition also copies with probability $1-r$ and otherwise redraws from $\mu$. This follows by interchanging the endpoints in $(1-r)\mu(x)\mathbf1_{x=y}+r\mu(x)\mu(y)$. In reverse, expose a new coordinate at its report date. Given the dates of the draws, its value is independent of the previously exposed coordinates. It enters with its marginal law, so conditioning on its reported value provides no evidence about the clock. Until a change, each backwards step stays at the displayed prefix with probability $1-r+rp_k$. Conditional on staying, its copy probability is $(1-r)/(1-r+rp_k)$. The earlier observations depend on the resulting prefix and newly exposed coordinates. They cannot distinguish those copies from redraws to the same prefix. This proves the update even conditioned on the complete history. Silence probabilities after a visible change are unnecessary and need not be independent.

Write $z_i=(1-r)^{a_i}$ and $v_i=\prod_{k<i}u_k$, with $v_0=1$ and the convention $v_{d+1}=0$. Given $W$, use at most $d+1$ cases. Case $j$ has probability $v_j-v_{j+1}$, for $0\le j\le d$, and

$$
 Z_i^{(j)}=\begin{cases} z_i/v_i & i\le j,\\ 0 & i>j.\end{cases}
$$

The last case is silence throughout. Gaps of length zero give no extra cases of positive probability. The same argument works with unequal independent live probabilities by using their product law and the appropriate individual marginals.

### Scaled ages

Take $r a_i\to\alpha_i\in[0,\infty]$. For finite ages use $z_i=e^{-\alpha_i}$, $c_k=e^{-(\alpha_{k+1}-\alpha_k)}$ and $u_k=c_k^{1-p_k}$ with $\alpha_0=0$. These substitutions follow directly from the powers above. For infinite ages set their $Z_i$ to zero and stop the calculation at the last finite age. Indeed $p_k\ge p_* = \min(s,q)^d>0$ and $(1-r)/(1-r+rp_k)\le 1-rp_*$, so uniformly $Z_i\le e^{-p_*r a_i}$. This avoids any quotient of two vanishing numbers. Tied limiting ages give the same answer in either order by zero limiting gap. Finitely many possible orders suffice even if the order changes along the sequence.

If observation storage starts with traffic, waiting for the finite-age prefix to fill costs $O(1/(Er))$ in normalized opportunity. Infinite-age labels can be ignored at vanishing loss by the uniform bound. Thus the limit does not require pretraffic memory.

## The maximizing action and its chambers

Define for any survival vector $u$ the best posterior score

$$
 G_W(u)=\max_{A\in\mathcal I}
 \left[s|A|+\sum_{i\in A}(W_i-s)u_i\right].
$$

At finite ages use the finite probabilities. In the limit use the scaled ones. The two values are

$$
 H_{\rm snap}(z)=\mathbb E_W G_W(z),\qquad
 \boxed{H(z)=\mathbb E_W\sum_{j=0}^d (v_j-v_{j+1})G_W(Z^{(j)})}.
$$

The first rule uses the latest vector only. For the second, compute the posterior from the observed changes and choose a maximizing action. Actions influence no future observations and each decision maximizes that epoch's conditional opportunities. The uniform delivery estimate transfers this maximum to limiting held capacity. Boundedness and the finite filter justify taking limits inside the sum.

For each $W$ the maximum is convex and piecewise affine in $u$, linear after adjoining a constant coordinate. A chamber for action $A$ is given by its displayed score being at least each competitor's. Intersecting those half-spaces across reports gives the chambers of $H_{\rm snap}$, also convex and piecewise affine. For equicardinal maximal actions, $s|A|=sM$ is a common intercept. In general it cannot be dropped. The inequality $H_{\rm snap}\le H$ also follows from $\mathbb E[Z_i\mid W]=z_i$. Equality requires a common maximizer across the positive-weight cases at each $W$, since each conditional regret is nonnegative.

For the full history the case probabilities depend on the gaps. In scaled time, multiplying all $z_i$ by the same factor in the allowed range preserves the gap probabilities and scales every posterior survival. Hence $H$ is convex piecewise affine on each such ray. For a single changed age one can recompute the displayed finite sums at the two profiles to get its exact marginal. Joint convexity in deterministic $z$ fails below.

## The exact test for any hereditary menu

Let $C=\{i:z_i=1\}$ and $U=N\setminus C$. These are actual zero delays in the finite opportunity calculation and zero scaled ages in the limit. In particular a fast positive integer delay can become current in the limit. The following three statements are equivalent.

1. $H=Y$.
2. For every $B\subseteq C$ there is one feasible action $A_B$ with $|A_B\cap(B\cup D)|=R(B\cup D)$ for **all** $D\subseteq U$.
3. No two labels of $U$ are joined in the rank function's dependency graph, using the terminology of Feige and Izsak. Join $i,j$ if some $S\subseteq N\setminus\{i,j\}$ has
   $$
    R(S\cup\{i,j\})-R(S\cup\{i\})-R(S\cup\{j\})+R(S)\ne0.
   $$

To prove the first equivalence, suppose $U\ne\varnothing$. Every supported history with current live subset $B$ admits **every** completion of $B$. Indeed in the first positive gap the posterior that a redraw occurred is one after a visible change and $1-c_k/u_k>0$ even in silence, with $k=|C|$. For infinite first stale age it is one. The mixture component keeping exactly $C$ therefore has positive weight. Every $B$ occurs. Conditional live regret vanishes precisely for an action optimal on every supported completion, which proves necessity. Choosing that action proves sufficiency. The empty $U$ case is immediate. This is the common-action principle of value of information applied to a delayed signal. See the [prior-work comparison](../oracles/age-literature.md).

For the second equivalence, a fixed action scores a constant plus a sum of indicators on the stale coordinates. All its second differences vanish. Conversely if those differences vanish, then for $D\subseteq U$,

$$
 R(B\cup D)=R(B)+\sum_{i\in D}\Delta_i(B),\qquad
 \Delta_i(B)=R(B\cup\{i\})-R(B).
$$

Indeed adding any other stale label preserves the increment, so telescope in any order. Heredity makes each increment zero or one. Put $P=\{i\in U:\Delta_i(B)=1\}$. A largest feasible subset of $B\cup P$ must use all of $P$ and $R(B)$ labels of $B$. It realizes the displayed formula on every completion. This constructs the action without a search over policies.

A circuit is a minimal excluded set. Two members of a circuit always give second difference $-1$ on the rest of that circuit. The reverse need not hold. In the conflict path $i,a,b,j$, the endpoints have second difference $-1$ on $\{a,b\}$ without sharing a circuit. A **positive** second difference can also force a loss. If $a$ alone competes with $b,c$ together, the ranks on $a,ab,ac,abc$ are $1,1,1,2$. The leaves interact even though the only circuits are $ab,ac$. Conditional on $a$ live, the gain from live observation equals the lesser posterior probability of the two events “both leaves live” and “both dead”. Indeed the live reward is one plus the indicator of two live leaves, and the held choice compares one with the sum of the leaf marginals. Under posterior independence and sum at least one this gives $(1-p_b)(1-p_c)$.

## Matroids

Assume augmentation. For feasible $I,J$ with $|I|<|J|$, some element of $J\setminus I$ can be added to $I$. Thus any maximal feasible subset of a set has maximum size there. An independent subset extends by additions to such a basis. If $i\notin D$ and $\Delta_i(D)=0$, no basis of $D$ accepts $i$. Extend one to a basis of any superset omitting $i$. It still cannot accept $i$ by heredity, so it is maximal even after $i$ is allowed. This proves decreasing rank increments.

**One order for all dates.** Visit reported-live labels youngest first, then reported-dead labels oldest first, reversing the age tie order on the second pass. Add whenever feasible. On each prefix the chosen subset is maximal since a rejected element cannot be added later. Consequently it has the prefix rank.

Given the redraw dates, some prefix $F$ has current reports. Write $B=W\cap F$ using the live set of $W$. The other labels $D=N\setminus F$ are unknown. The score of any action conditional on dates and history satisfies

$$
 q|A\cap B|+s|A\cap(B\cup D)|\le qR(B)+sR(B\cup D).
$$

Both $B$ and $B\cup D$ are prefixes of the visit order. The rule reaches equality for all possible dates at once, so even announcing the dates would give no increase in opportunity. This establishes the [matching result](multi-mixed.md) using only matroid axioms.

**Closed form and marginal.** For an arbitrary deterministic $F$ set

$$
 L(F)=\mathbb E_X[qR(X\cap F)+sR((X\cap F)\cup F^c)],\qquad
 w_i=L(F_i)-L(F_{i-1}).
$$

The actual prefix contains label $i$ with probability $z_i$, independently of $W$. Telescope from $L(\varnothing)=sM$ to $L(N)=Y$ to obtain

$$
 \boxed{H=H_{\rm snap}=sM+\sum_{i=1}^d z_i w_i},\qquad
 Y-H=\sum_i(1-z_i)w_i.
$$

At fixed strict age order the slope in $z_i$ is $w_i$. For ties the sum over the tied block is unchanged by its internal order. Conditioning on $i$'s bit for $i\notin F$, with $B=X\cap F$ and $D=F^c\setminus\{i\}$, gives

$$
 L(F\cup\{i\})-L(F)
 =sq\,\mathbb E[\Delta_i(B)-\Delta_i(B\cup D)].
$$

This is nonnegative. As $F$ grows, couple by the same $X$. Then $B$ grows while $B\cup D$ shrinks, so the gain decreases. Hence $L$ is monotone submodular. More generally,

$$
 H(z)=\int_0^1 L(\{j:z_j\ge u\})\,du .
$$

Increasing $z_i$ from $a$ to $b$ adds the integral over $a<u\le b$ of the preceding gain with $F=\{j\ne i:z_j\ge u\}$. Setting any subset of reports to current therefore also has diminishing returns for any starting profile.

**Circuit criterion.** If no circuit contains two stale labels, take a basis $J$ of $B\subseteq C$. Append every $i\in U$ for which $J\cup\{i\}$ is feasible. Any obstruction would require at least two appended labels and hence contain a forbidden pair in a minimal obstruction. For every completion the live part of this action is maximal in the live set. The omitted live current labels and the excluded stale ones could not be added even to $J$. Augmentation gives maximum rank. Conversely a pair in a circuit always forces loss by the graph test. Quantitatively for $i,j$ in circuit $K$,

$$
 Y-H\ge (1-\max(z_i,z_j))s^{|K|-1}q^{d-|K|+1}.
$$

On a redraw more recent than both reports, grant the dates and all current bits except $i,j$. With the other live bits fixed to $K\setminus\{i,j\}$, every action misses some $x\in K$. Choose $t\in\{i,j\}$ different from $x$. Then $K\setminus\{t\}$ is a consistent fully feasible live set on which the action loses at least one. Its probability, including the specified other bits, gives the bound. The static matroid query criterion also follows from Merino and Soto's uncertainty analysis, as discussed in the [survey](../oracles/age-literature.md). The clock calculation supplies the transfer to delayed reports.

## What characterizes matroids

The circuit test alone is too weak to recognize a matroid. The maximal feasible sets $abc,ad,bd,cd$ violate augmentation, but the circuits $abd,acd,bcd$ cover every pair. A single stale label is always harmless by the graph test.

There is a stronger characterization. For $d\ge1$ fix **any** $0<s<1/d$. Each of the following is equivalent to augmentation.

* The stated age-order greedy rule is optimal for every report and profile.
* Latest reports alone attain the full-history optimum for every scaled age profile.
* The full-history value is piecewise affine on a finite polyhedral subdivision of the survival cube.

For the forward directions use the matroid formula. If augmentation fails, some restriction $D$ has a maximal feasible $J$ of size less than $R(D)$. Indeed take the union of the two sets witnessing failed augmentation. Reporting $D$ live and visiting $J$ first at zero scaled ages already defeats greedy. The strict gap persists for sufficiently small distinct ages in that order by continuity of the snapshot scores.

To prove the remaining converses let $T=D\setminus J$ have common survival $x\in(0,1)$ and $C=N\setminus T$ be current. Fix $W$. For an action define

$$
 b_A=|A\cap W\cap C|+s|A\cap T|,\quad
 b_* = \max_A b_A,\quad
 m_A = \sum_{i\in A\cap T}(W_i-s),\quad p=\mu_C(W_C).
$$

The observed prefix remains quiet with probability $v=x^{1-p}$. Conditional on silence the stale survival is $x/v$, otherwise zero. Averaging the two optima gives

$$
 H_W(x)= b_*+\max_A\big[m_A x-(b_*-b_A)x^{1-p}\big].
$$

Each term inside the maximum is convex. On the positive-probability report $W=D$, the best actions after a visible change must contain all of $J$. Missing one loses a unit that $s|T|<1$ cannot replace. By maximality they then contain no element of $T$. Near $x=1$, silence instead forces a larger count inside $D$ since the scores there tend to $|A\cap D|$. Thus the two maximizing sets are disjoint and history gives a strict gain. Also $0<p<1$ and every active quiet action has $b_*-b_A>0$ near one. Each such term is strictly convex there, so the finite maximum is strictly convex as well. Averaging over $W$ preserves strict convexity on this interval. This excludes finite piecewise affinity even on the two-age slice. The restriction on $s$ supplies one common test law for the converse. The matroid conclusions hold for every $0<s<1$.

## A failure of convexity in the original survival coordinates

Take the three-link conflict again with $s=1/3$. Give the centre survival $t$ and both leaves $x=1/4$, with $1/3\le t\le1/2$. The full-history value is

$$
 H(t,x,x)=\frac23+\frac4{27}
 \left[\frac16+\frac{2t-1}{3}\left(\frac{x}{t}\right)^{2/3}\right].
$$

For a dead centre report, even the least possible leaf sum is at least $2s(1-t)$ since each leaf survival is at most $t$. For a live centre report the centre scores $s+qt\le2s$. The leaves still win after any visible centre change or with at least one reported live leaf. With both leaves reported dead and centre live, an event of probability $4/27$, silence has probability $v=(x/t)^{2/3}$. It reduces the leaf sum to $2s(1-x/v)$, below the centre score since $2sx=1/6>(s-qt)v$. Add the resulting improvement over always choosing both leaves. This gives the display. Using only the latest reports replaces $v$ by one and strictly loses for $t<1/2$.

The nonlinear part is a positive multiple of $2t^{1/3}-t^{-2/3}$, strictly concave throughout this interval. Even with the order fixed the convex posterior decision function need not give a convex function of the deterministic survival factors.

## Exact replay

The [rational calculator](../../scripts/experiments/age_structure.py) uses decimal masks of maximal actions, with label one the low bit. Run from the routing directory.

```sh
python scripts/experiments/age_structure.py
python scripts/experiments/age_structure.py --facets 1 6 --ages 2 4 4 --s 1/3 --r 1/3
```

The second command gives $40322/59049$ with full history and $4466/6561$ with the latest reports. The first command independently sums the forward Markov paths in two finite experiments, comparing the **entire** conditional mask law at each of 96 histories from 36,864 paths with the backwards calculation. It checks three rational points of the concavity example and the greedy, prefix and marginal identities on the binary Fano matroid and a matroid with a loop. These are finite checks. The arguments above supply the general filter, limit and structural proofs.

## Connected nodes

- Uses [Which delays actually cost throughput?](multi-mixed.md)
- Uses [The full cost and delivery boundary for a held matching on any bipartite graph](matching-held.md)
- Uses [When can one choice serve every completion?](../oracles/age-census.md)
- Uses [Which parts of the age and feedback results follow from prior work?](../oracles/age-literature.md)
- Enables [The complete-history optimum is convex in the deterministic survival factors](../friction/age-history.md)
- Enables [Four ranks witness a strict information loss](../sea/age-rank.md)
- Enables [An age–capacity theorem for scheduled networks with finite storage](age-payoff.md)
- Enables [When do link ages combine along a route?](age-series.md)
- Enables [Which reports should be refreshed?](age-refresh.md)
- Enables [Which stale reports cost throughput under interference?](../direct/tree-hard.md)
- [Research index](../../INDEX.md)
