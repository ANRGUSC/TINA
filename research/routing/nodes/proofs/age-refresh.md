---
id: "proof-age-refresh"
title: "Which reports should be refreshed?"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-age-structure", "proof-multi-mixed", "proof-age-series", "oracle-age-census", "oracle-age-literature"]
enables: ["oracle-age-robust", "oracle-age-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_refresh.py", "command": "python scripts/experiments/age_refresh.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Which reports should be refreshed?

With independent fair live bits on a matroid, choosing the largest expected marginal gain at each step earns at least **64.57%** of the best gain from a fixed set of $k$ reports. Resolving early ties by matroid intersection raises this to **69.67%**. Greedy can miss the optimum even with the best tie choices. If each answer arrives before the next query, conditional greedy is **exact** for every budget. On conflict graphs, every fixed-set greedy tie rule can earn a vanishing fraction of the available gain.

## Decision and objective

Let $E$ have $n$ labels, $X$ be their live set with independent probability $0<s<1$, and $q=1-s$. A refresh reveals one bit of this draw at unit cost. All other reports are uninformative. Select a feasible set after the reports, scoring its number of live labels. There is no service feedback. The fixed-set problem chooses $F$ before seeing any bit and maximizes the **increment** $g(F)=L(F)-L(\varnothing)$ for $|F|\le k$. Here $L$ averages the best conditional score. This is also the current versus infinitely old split in the [age model](age-structure.md), with scaled ages zero and infinity. The adaptive problem below is a separate, single-draw experiment.

For a matroid of rank function $R$ write $M=R(E)$, $B=X\cap F$ and $U=E\setminus F$. A basis of $B$ extended inside $B\cup U$ achieves the conditional optimum $qR(B)+sR(B\cup U)$. In particular $L(\varnothing)=sM$. For $i\in U$ put $\Delta_i(A)=R(A+i)-R(A)$. Averaging the two new optima over the answer on $i$ gives the conditional gain

$$
sq\,[\Delta_i(B)-\Delta_i(B\cup(U-i))]\in\{0,sq\}.
$$

Rank increments decrease with inclusion. With more answers $B$ grows and $B\cup(U-i)$ shrinks, so the conditional gain can only fall. Averaging over the same draw gives the [diminishing returns inequality](multi-mixed.md) for $g$.

## A fixed set with a guarantee

Start at the empty set. Add a label maximizing $g(F+i)-g(F)$ until $k$ labels have been chosen, where $1\le k\le n$. Write $G_j$ for gain after $j$ choices and $O$ for the optimum. Adding the optimal set to the current set, one element at a time, shows
$$
O-G_j\le k(G_{j+1}-G_j).
$$
This gives $G_k\ge[1-(1-1/k)^k]O$.

**Unequal initial ages.** This last bound still holds for a menu of fixed age reductions, one unit of budget per option. An option can improve several reports to specified ages. Take the youngest offered age for each label, including its original age. For each elapsed time $t$ since redraw, the current labels form the union of a baseline set with the sets supplied by the selected options at $t$. Composing $L$ with this union preserves monotonicity and diminishing returns by adding the labels of an option one at a time. The matroid age law averages these values over $t$, preserving both properties. Subtract the baseline before applying the bound. This uses a common redraw clock and a fixed menu chosen before observations. It applies to finite-age live opportunities and to the limiting held rate.

### A sharper bound for current versus uninformative reports

Call $F$ eligible if it is independent and $E\setminus F$ spans the matroid. This is common independence in the matroid and its dual. Let $\nu$ be the largest eligible size. Then

$$
g(F)\le sq|F|,\qquad g(F)=sq|F|\ \Longleftrightarrow\ F\text{ is eligible}.
$$

Indeed $R(B)\le |B|$ and $R(B\cup U)\le M$ in the conditional formula. Equality requires both bounds on every answer pattern. Use $B=F$ and $B=\varnothing$ for necessity. Eligibility suffices on every pattern.

Two more estimates yield a stronger guarantee.

1. Any maximal eligible set $S$ has $2|S|\ge\nu$. Split a maximum eligible set into those elements spanned by $S$ in the original matroid and the rest. The rest must be spanned by $S$ in the dual by maximality. Each part is independent in its respective matroid and has size at most $|S|$.
2. Write $u=\max(s,q)$. Then $O\le g(E)\le u\nu$. For every $A$, take a basis of $A$ and use some of it to extend a basis of its complement to a full basis. The unused part is eligible and has size $R(A)+R(E\setminus A)-M$. The maximum over $A$ equals $\nu$ by taking $A$ eligible of maximum size. Let $D(p)$ denote expected rank at independent density $p$ minus $pM$. Averaging with $A=X$ gives $D(s)+D(q)\le\nu$. For $q\le s$, thinning the live set and retaining the surviving members of its basis gives $D(q)\ge(q/s)D(s)$. For $q\ge s$, add each missing label with probability $(q-s)/q$ and count the additions in a basis extension. This gives $D(q)\ge(s/q)D(s)$. In either case $g(E)=D(s)\le u\nu$.

While eligibility can be preserved, every greedy step preserves it. If this lasts all $k$ steps the result is optimal. Otherwise let $h$ be the length of this initial segment. Ordinary greedy has $h\ge\nu/2$. One can instead find a maximum eligible set by matroid intersection or enumeration and take its labels first, resolving greedy ties. This gives exact optimality for $k\le\nu$ and $h=\nu$ otherwise.

For $O>0$, set $a=(k-h)/k$. The bounds $O\le ksq$ and $O\le u\nu$ give

$$
\frac{O-G_k}{O}\le e^{-a}\frac{O-hsq}{O}
 \le e^{-a}\min(a,v)\le v e^{-v},\qquad
v=\begin{cases}
1-\min(s,q)/2 & \text{ordinary greedy},\\
u & \text{maximum eligible set first}.
\end{cases}
$$

The first step iterates the marginal inequality from $h$ onward. The last uses that $a e^{-a}$ increases up to one. These are guarantees with exact marginal values. Evaluating them can require enumerating many live sets.

### Why an optimal tie rule is insufficient

Use source neighborhoods in a bipartite matching, independent fair bits and alphabetical labels.

* With $ABCDEF,CDEF,EF$ and three reports, choosing $C,D$ first is greedy. Every next choice gives total gain $11/16$. Choosing $A,C,E$ earns $3/4$, since both that triple and its complement are bases.
* With $ABDEGHI,CDEI,FGHI$ and seven reports, **every** greedy run gains $333/256$. It leaves one label of $CDE$ and one of $FGH$ unobserved. The only optimal omissions are $AI$ and $BI$, giving gain $334/256$. The baseline is $3/2$. The counts of distinct reachable greedy sets after each step are $9,35,63,45,45,18,9$.

## Adaptive refresh on one draw

Inspect one bit at a time before selecting the transmission set. After any answers, contract the known live elements and delete the known dead ones. The residual matroid on $U$ has rank $R(B\cup A)-R(B)$ on $A\subseteq U$. An **active** element is neither a loop nor a coloop in that matroid. Equivalently, the conditional gain displayed above is $sq$. Query any active element until the budget runs out or none remain.

Let $\tau$ count queries to exhaustion without the cap. Its law is independent of the active choices. With $T$ the original Tutte polynomial,

$$
\mathbb E[t^\tau]=(st)^M(qt)^{n-M} T(1/(st),1/(qt)),\qquad t>0 .
$$

This is the [partial computation tree of Ardila and Postnikov, p. 4371](https://fardila.com/Articles/powerideals.pdf#page=15) with probability weights. Indeed the Tutte subset formula sums $(x-1)^{M-R(A)}(y-1)^{|A|-R(A)}$ over $A\subseteq E$. Splitting according to membership of an active element gives the deletion and contraction polynomials added together. A leaf with $i$ coloops and $j$ loops has polynomial $x^iy^j$. Thus the number of leaves with these counts is the corresponding coefficient of $T$. Each path to such a leaf contracts $M-i$ successes and deletes $n-M-j$ failures. Multiplying each path probability by $t$ per query gives the formula, also after conditioning on any private coins.

For graphic matroids this path probability and length also appear in [Diwan, Hellerstein, Khanna and Song, Corollary A.1](https://arxiv.org/abs/2610.40844), on the expected queries needed to identify a minimum spanning tree. Here each active query has a known conditional value for service even if the budget ends before identification.

A loop or coloop has zero gain and removing it either way leaves the same residual problem on the other labels. Its independent answer can be simulated by a coin without spending budget. Hence one can discard inactive queries and extend any early stop by active queries at no expected loss. Summing conditional gains up to the cap proves that **every active rule is optimal**, with gain $sq\,\mathbb E\min(k,\tau)$.

For two separate sources with neighborhoods $ABC$ and $DEF$, fair bits and $k=3$, the best fixed allocation splits one and two, gaining $1/4+3/8=5/8$. Query one per source and use the last query in a group whose first bit failed, if any. The gain is $1/2+(3/4)(1/4)=11/16$.

## Failures outside the matroid calculation

**Conflict graph.** In a three-vertex star the maximal actions are the center or both leaves. With fair bits the baseline and every singleton value are one. Any two reports give $9/8$. Thus diminishing returns fails. Take $m$ disjoint such stars and a disjoint clique on $2m+1$ vertices. Values add across components. For $j\le2m$ reports in the clique, its gain is $(1-2^{-j})/2$, since if all observed bits fail an unobserved choice remains. Each marginal is positive. With $k=2m$ greedy spends every query in the clique, gaining less than $1/2$. Two reports per star give $m/8$. Even the best greedy tie rule has gain ratio below $4/m$.

**Series links.** Choose one of two [disjoint two-link routes](age-series.md), $a_1a_2$ or $b_1b_2$, with independent fair links on each common redraw. In the limiting held service law, both links of a selected path must work. Individual links have scaled ages zero if selected and infinity otherwise. The held value is $3/8$ observing just $a_1$ and remains $3/8$ upon adding either $b_1$ or $b_2$. Adding both gives $7/16$ by taking a fully known live second path when possible and otherwise the first. The second report on that path has increasing marginal value. The failure already occurs with a rank-one choice among paths.

## Exact checks

Run [the calculator](../../scripts/experiments/age_refresh.py) with `python scripts/experiments/age_refresh.py`. It uses [the census](../../scripts/experiments/age_census.py) of nonempty deletion-closed families, including loops. For each $F$ and $B\subseteq F$ maximize $2|A\cap B|+|A\cap U|$ over maximal actions $A$. Sum these integers over $B$ and divide by $2^{|F|+1}$. Test all two-element diminishing returns inequalities and propagate every maximizing extension of each reachable greedy set. Compare with every set of the same size. Ratios omit zero optima.

Counts are up to relabelling. A class is forced if some budget defeats all ties. A tie loss counts only classes with a bad choice at some budget and no forced loss at any budget.

| Labels | Matroids | Matroid tie loss | Other families | Other families violating diminishing returns | Other tie loss | Other forced |
|---:|---:|---:|---:|---:|---:|---:|
| 0–2 | 7 | 0 | 0 | 0 | 0 | 0 |
| 3 | 8 | 0 | 1 | 1 | 0 | 0 |
| 4 | 17 | 0 | 12 | 11 | 3 | 0 |
| 5 | 38 | 0 | 171 | 166 | 104 | 0 |
| 6 | 98 | 3 | 16,254 | 16,146 | 15,046 | 8 |

No matroid through six labels has a forced loss or violates diminishing returns. The smallest greedy ratio there is $11/12$. For other families the worst ratio is zero with adverse ties and $9/10$ with best ties. The latter occurs at $k=4$ with maximal actions $AB,ACD,BCE,BDF,AEF,CDEF$.

The adaptive check optimizes over all next queries at each of 82,312 matroid observation states. It verifies equality with the capped count, independence of the full count law across active choices and the Tutte formula on each initial matroid by polynomial evaluation at $n+1$ points. Six matroid and budget pairs show a strict adaptive improvement. These finite checks use fair bits. The general guarantees and adaptive argument above are written proofs.

## Connected nodes

- Uses [When dated reports determine capacity](age-structure.md)
- Uses [Which delays actually cost throughput?](multi-mixed.md)
- Uses [When do link ages combine along a route?](age-series.md)
- Uses [When can one choice serve every completion?](../oracles/age-census.md)
- Uses [Which parts of the age and feedback results follow from prior work?](../oracles/age-literature.md)
- Enables [Which comparisons survive paid signalling, receipts and short runs?](../oracles/age-robust.md)
- Enables [What was checked in the age and feedback cycle](../oracles/age-audit.md)
- [Research index](../../INDEX.md)
