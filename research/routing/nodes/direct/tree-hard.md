---
id: "direct-tree-hard"
title: "Which stale reports cost throughput under interference?"
state: "SD"
track: "direct"
status: "partial"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["sea-age-rank", "proof-age-payoff", "proof-age-structure"]
enables: ["oracle-tree-remote", "oracle-tree-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/tree_hard.py", "command": "python scripts/experiments/tree_hard.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Which stale reports cost throughput under interference?

**Target 1, rung 8.** With full support, delay costs throughput exactly when **two stale vertices lie in one connected component** of the conflict graph. One graph search decides this, even on graphs where finding a best schedule is hard. The amount of throughput requires a different calculation.

| Task under pairwise interference | Result |
|---|---|
| Test zero loss or buy the cheapest full recovery | Linear time on all graphs |
| Compute exact report-only throughput with all ages one and fair bits redrawing at rate $1/2$ | #P-hard on bipartite graphs and on their complements |
| Keep age one and rate $1/2$, allow unequal rational live probabilities | #P-hard even on trees of diameter four |
| Given a decomposition of fixed width and independent posterior weights | Polynomial time for a fixed number of weight values, deterministic fully polynomial relative approximation for arbitrary rational values |
| Approximate throughput when each weighted schedule can be optimized in polynomial time | Randomized fully polynomial relative approximation, including on perfect graphs |

## What each controller observes

A simple graph $G$ on $n$ vertices permits all independent sets $A$. Saturated links make one attempt each when selected and drop failures. The on/off live mask $X$ gives $|A\cap X|$ deliveries. The remote controller receives the complete histories of bit $i$ through age $a_i$, including pretraffic monitoring. Live control sees the current mask. Neither gets service acknowledgements or receipts, isolating the value of the reports. There are no queues or signalling charges, no tree or queue sender and no price claim. These are static rewards in the [scheduled model](../proofs/age-payoff.md). They also count opportunities in the [buffered model](../proofs/age-structure.md), where fixed-rate deliveries need a separate argument.

Let $R(S)$ be the independence number of $G[S]$, $W_i$ the posterior probability that $i$ is live and $M(w)=\max_A\sum_{i\in A} w_i$. The exact optima are $Y=\mathbb E R(X)$ and $H=\mathbb E M(W)$ since actions affect no future reports. Here $H$ denotes the fixed-rate value called $H_r$ in the scheduled model.

Use stationary copy-or-redraw bits. A common clock redraws the whole mask from a full-support law $\mu$ with probability $r>0$ each epoch. Alternatively, independent clocks redraw independent bits with probabilities $r_i>0$ from Bernoulli laws of means $0<s_i<1$. Put $z_i=(1-r_i)^{a_i}$, taking $r_i=r$ on the common clock and $z_i=1$ at age zero. Call $i$ stale if $z_i<1$.

## Why a path suffices

The [four-rank test](../sea/age-rank.md) asks whether a pair $i,j$ changes the diagonal sum on any background $S$ omitting both. Across different components the mixed difference vanishes by additivity. In a single component take a shortest path of $d$ edges between them. It has no chord. Take exactly its interior as $S$, even if some interior vertices are themselves stale. Alternating vertices attain the path rank and disjoint adjacent pairs give the matching upper bound. Thus

$$
R(S\cup\{i,j\})+R(S)-R(S\cup\{i\})-R(S\cup\{j\})
=\left\lceil\frac{d+1}{2}\right\rceil+\left\lceil\frac{d-1}{2}\right\rceil-2\left\lceil\frac d2\right\rceil=(-1)^d .
$$

The [dependency graph of Feige and Izsak, Definition 2.9](https://eccc.weizmann.ac.il/report/2013/095/download/#page=4) for this rank therefore replaces each component by a clique. Adjacent stale vertices give the negative sign. The two leaves of a three-vertex path give the positive sign.

To see why a delayed history still pays for the witness, grant all redraw dates and all other current bits. Consider the event that both endpoints were redrawn after their respective last reports. Its probability $q$ is $1-\max(z_i,z_j)$ on the common clock and $(1-z_i)(1-z_j)$ on independent clocks. On this event no endpoint report concerns its present draw. On the common clock, observations in the last draw repeat parts of the granted background. On independent clocks the new endpoint draws are independent of every other process. Given background $S$, no one action attains all four ranks, since its own mixed difference is zero. It loses at least one on some completion, even after using its coins to pick the action. Averaging gives

$$
Y-H\ \ge\ q\ \min_{T\subseteq\{i,j\}} \mu(S\cup T)>0 .
$$

Here $\mu$ on independent clocks denotes the product law. Conversely, with at most one stale vertex in each component, take a best set on the known live vertices there. If adding the stale vertex raises rank, use an optimizer of that larger rank instead. Removing the vertex loses just one and leaves an old optimizer. In either case the chosen action wins on both completions.

Search components and count stale vertices in $O(n+|E(G)|)$ time. With nonnegative individual refresh costs, leave a most expensive stale vertex in each affected component and refresh the rest. Finding the winning action itself can still require a maximum independent set. Support matters. On a single edge supported only on $00,11$, either endpoint wins always. In the slow-redraw limit use $z_i=e^{-\alpha_i}$, including zero at infinite scaled age. The lower bound persists. For sufficiency, treating a latest report with $z_i\to1$ as current costs vanishing expected service by a union bound.

## Counting even when individual schedules are easy

For all complexity claims take an explicit graph and independent fresh bits, with rational probabilities in binary. For independent clocks at any ages, or a common clock at **equal** ages, the latest reported bits $B_i$ are independent Bernoulli variables of means $s_i$. The Markov property gives

$$
W_i=(1-z_i)s_i+z_i B_i .
$$

Only the posterior marginals enter the schedule. The actual current bits can be dependent conditional on the reports. Use explicit rational survivals or finite integer ages in unary to count bit complexity. No hardness argument needs an age larger than one.

Our counting source is the number $I(F)$ of independent sets of a bipartite graph $F$. Complementing a vertex subset bijects these with vertex covers, whose counting problem is #P-complete by [Provan and Ball (1983)](https://doi.org/10.1137/0212053). All reductions below are polynomial-time Turing reductions. These are written arguments with finite checks, with no priority claim.

**One call on a complement.** Remove isolated vertices of $F$, accounting for a factor two per removal, and handle the empty graph directly. Set $G=\overline F$. Every independent set of $G$ extends to a pair, and none is larger. At $s_i=r_i=1/2$ and $a_i=1$, weights are $1/4,3/4$. For the reported live set $B$ the best pair earns $(1+R(B))/2$. Its rank is two if $B$ contains an edge of $F$, one if nonempty and independent in $F$, and zero if empty. Therefore, with $n$ remaining vertices,

$$
H=\frac32-\frac{I(F)+1}{2^{n+1}} .
$$

**Bipartite graphs at the same fixed parameters.** First, recover the expected rank of any bipartite graph $J$ under independent vertex retention $p=1/4$. Give each of its $m$ vertices a private leaf and query $H$ on the resulting bipartite graph. Every maximal action now picks one from each pair. Starting from all leaves, replacing a leaf by its parent is profitable exactly when the parent's report is one and the leaf's zero. These events are independent of probability $p$ and each improvement is $1/2$. Hence $2H-m$ is the desired expected rank.

Let $F$ have $a$ left and $b$ right vertices. Form $J$ from $F$ by adding $t$ right vertices adjacent to every original left vertex and attaching $u$ private leaves to each original left vertex and $v$ to each original right vertex. Retain every vertex with probability $p$. A rank optimizer can take all retained leaves by exchanging away any parent with a retained leaf. Subtract their mean $p(au+bv)$. The original vertices still available are independent with probabilities $x=p(1-p)^u$ on the left and $y=p(1-p)^v$ on the right.

Write $D$ for the rank on these available original vertices minus their available right count, so $0\le D\le a$. Subtract also $by$. With $j$ new right vertices available, using any of them excludes the whole left side and allows every available right vertex. The remaining expected value is therefore

$$
\sum_{j=0}^t {t\choose j} p^j(1-p)^{t-j} f_j,
\qquad f_j=\mathbb E_{x,y}\max(D,j).
$$

For $t=0,\ldots,a$ this triangular system has diagonal $p^t$. With $f_{-1}=f_0$ and $f_{a+1}=a+1$, the second difference $f_{k+1}-2f_k+f_{k-1}$ is $\Pr_{x,y}(D=k)$. Interpolate in $y$ at $v=0,\ldots,b$ to evaluate at $1/2$, since the degree is at most $b$. For $h=x/(1-x)$ interpolate

$$
(1+h)^a\Pr_{x,1/2}(D=k)
$$

at $u=0,\ldots,a$. This is a polynomial in $h$ of degree at most $a$. Its $h^k$ coefficient sums over left subsets of size $k$. For each, $D=k$ exactly when the entire available set is independent. Multiply the coefficient by $2^b$ and sum over $k$ to recover $I(F)$. The $(a+1)^2(b+1)$ queries use graphs of quadratic size. The rational systems have polynomial dimension and polynomial entry bit lengths, so clearing denominators and using determinant bounds also gives polynomial bit complexity.

Both classes are perfect. The scaled integer $4\cdot 2^n H$ on either class at these fixed parameters is in #P. Guess the reports and one integer from $1$ to $3n$, accepting up to the optimal score in quarter units. [Grötschel, Lovász and Schrijver (1984), §6](https://www.zib.de/userpage/groetschel/pubnew/paper/groetschellovaszschrijver1984b.pdf#page=22) give polynomial optimization of a weighted stable set on perfect graphs. Thus the scaled count is #P-complete under the stated reductions.

## Hardness on a tree with unequal live probabilities

Keep age one and redraw rate $1/2$ throughout. First encode $I(F)$ as a subset sum in which every solution uses exactly $k$ of $m=2k$ labelled positive weights $w_i$. Take one binary variable per vertex and one slack bit per edge, $k$ variables in all. Use a base-four column for each edge and a tag column per variable. Give each variable two items, both with a one in its tag. Its true item also has ones at all incident edges for a vertex, or at its own edge for a slack bit. All other digits are zero. Set the target $T$ to all ones. No column can carry. Exactly one item per variable is required. Each independent vertex subset has a unique choice of slack bits and a conflicting subset has none.

For a pair of adjacent vertices with live probabilities $x,1-x$, where $0<x<1/2$, the first posterior weight exceeds the second only on reports $10$. That event has probability $x^2$ and the excess is $x$. Build a tree from one central pair of parameter $t$ and $m$ branch pairs of parameters $d_i$. Connect the first vertex of each branch to the first central vertex. This tree has diameter four. With the first central vertex excluded, the expected score is

$$
A(t)=1-t+\sum_i(1-d_i+d_i^3).
$$

Taking that central vertex instead can gain $t$ but sacrifices the positive branch excesses. Thus with independent $Z_i\sim\operatorname{Bernoulli}(d_i^2)$,

$$
\frac{H(t)-A(t)}{t^2}=\mathbb E\left(t-\sum_i d_i Z_i\right)_+ .
$$

Set $L=4(m+1)$, $0<\lambda<1/(1+\sum_i w_i)$ and $d_i=(1+\lambda w_i)/L$. Query at $t_j=(k+\lambda(T+j))/L$ for $j=-1,0,1$. These parameters all lie in $(0,1/2)$ for nonempty instances. The possible sums equal $t_0$ precisely for the target solutions. Different cardinalities are separated from $t_0$ by more than $\lambda/L$, and other equal-cardinality sums by at least $\lambda/L$. The second difference of the normalized values divided by $\lambda/L$ is exactly the mass of the solutions.

This mass is a polynomial in $\lambda$ of degree at most $2m$. Interpolate at $2m+1$ distinct admissible rationals, for instance equally spaced interior points. At zero the polynomial gives $I(F) p_0^k(1-p_0)^{m-k}$ with $p_0=L^{-2}$. The interpolation keeps the original solution set fixed even though other sums collide at zero. All input and intermediate bit lengths are polynomial. This proves hardness with only the live probabilities varying. A plain star at equal survival remains easy, since the total posterior leaf weight is a constant plus the survival times the number of positive leaf reports, whose distribution follows by convolution.

**Unequal independent redraw rates suffice on a star.** Keep age one, set every prior to $s=1/(2m)$, put $h=s/(1+\sum w_i)$ and use leaf survivals $h w_i$. Their total weight is $C+hZ$ with $C=s(m-h\sum w_i)$ and $Z=\sum w_i B_i$. In three queries choose centre survival $(C+h(T+j)-s)/(1-s)$ for $j=-1,0,1$. This lies in $(0,1)$ since $s<C\le C+h(T+j)\le 1/2+s<1$. A low centre report loses to the leaves. A high one gives exactly $C+h(T+j)$. Thus $H_j=ms+sh\,\mathbb E(T+j-Z)_+$. Dividing the second difference by $sh\,s^k(1-s)^{m-k}$ recovers $I(F)$.

## Algorithms at bounded treewidth

Suppose a rooted tree decomposition of fixed width $w$ is supplied. First assume independent two-point weights. Assign each vertex's weight to the highest bag containing it. For each independent subset of a bag keep the best score in its subtree for that exact bag choice, counting only weights assigned inside the subtree. Start with locally assigned scores. For each child add the best entry of its vector agreeing on the shared vertices. The connected occurrences of every vertex and the bag covering every edge justify both compatibility and separation of distinct child subtrees.

Keep the distribution of the **whole vector**. Its entries share random inputs. Child vectors and the local scores come from disjoint variables, so merge one child at a time by multiplying masses and gathering equal vectors. At the root average the maximum. If the union of the weight supports has $c$ values, each entry is a sum specified by at most $c$ counts between zero and $n$. There are at most $(n+1)^{c2^{w+1}}$ vectors per step. Masses have polynomial bit length using the product of the input denominators. This proves exact polynomial time for fixed $c,w$, including live throughput with arbitrary independent probabilities.

**Mixed ages on a common clock.** Exact polynomial time still holds for a fixed number of distinct $(s_i,a_i)$ types at fixed width with unary ages. In the [history filter](../proofs/age-structure.md), guess the total positive report count per type and the case of the first visible change going backwards, including silence. Only prefixes ending at age boundaries matter. Their displayed probabilities are products of $s_i$ or $1-s_i$ determined by the guessed counts. Thus the case probability and the two weights per type are fixed. Run the independent reported-bit calculation for those weights, carrying actual positive counts per type alongside the vectors. Retain matching counts only at the root, weight by the case probability and sum over guesses. This works because the latest bits themselves have product law. It avoids treating the posterior weights under mixed ages as independent.

**Deterministic approximation.** For arbitrary independent rational weights in $[0,1]$ with two possible values each and $0<\epsilon<1$, let $b$ count bags and $u$ be the least positive input weight, returning zero if absent. After each child merge round each positive entry down to the grid $u(1+\epsilon/b)^j$ for integers $j\ge0$. Keep zero exact. Additions of nonnegative values and maxima preserve a common lower multiplicative bound. There are fewer than $b$ merges, so every realization, hence its expectation, retains at least $(1+\epsilon/b)^{-b}\ge1-\epsilon$ of its value. Up to $n$ the grid has $O(1+(b/\epsilon)\log(n/u))$ levels of polynomial bit length. Local unrounded vectors have constant support for fixed width. The same vector algorithm is therefore a fully polynomial approximation scheme for $H$. A relative guarantee for $Y-H$ does not follow by subtraction.

## Randomized approximation on perfect graphs

Return zero for an empty graph. Even tiny live probabilities admit a relative guarantee. Write $b=\sum_i s_i$ and $S=\sum_i W_i$. Choose vertex $i$ with probability $s_i/b$ and sample the reports conditional on its **current** bit being live. This multiplies report probabilities by $S/b$ after averaging over $i$, by Bayes' rule. For independent posterior weights tilt only the chosen coordinate by $W_i/s_i$. For mixed ages on a common clock, draw the current product mask conditional on that bit, simulate backwards through the oldest report and use the history filter. The reverse transition also copies or redraws, by detailed balance.

The estimator $bM(W)/S$ is defined almost surely under this sampling law, is unbiased for $H$ and lies in $[b/n,b]$ since every singleton is feasible. In particular $H\ge b/n$. Averaging $\lceil 8n/\epsilon^2\rceil$ copies gives relative error at most $\epsilon$ except with probability at most $1/8$ by $\mathbb E[(bM/S)^2]\le bH$ under the tilted law and Chebyshev's inequality. Taking a median of $O(\log(1/\eta))$ independent batches reduces failure below $\eta/2$ by the binomial bound. Exact rational sampling by rejection from the next power of two accepts with probability at least half. Cap trials per draw logarithmically in the total draw count divided by $\eta$ and charge at most $\eta/2$ more for any timeout. With a polynomial weighted optimization algorithm this gives a fully polynomial randomized approximation scheme.

## Checks and limits

Run `python scripts/experiments/tree_hard.py` for the [exact checks](../../scripts/experiments/tree_hard.py). On all 1,099 labelled graphs with one through five vertices, 10,650 pair tests agreed with paths. Direct intersection of the winning actions gave 25,452 strict cases among 33,866 graph and stale-set choices. The complement identity passed all 265 isolate-free graphs on two specified sides of size three. The bipartite reduction recovered all 16 counts on sides of size two using 432 queries. The diameter-four reduction used 39 queries on 14 vertices to recover the three independent subsets of one edge. Three star queries recovered the same count. Cycle graphs of sizes four through seven checked vector integration, geometric rounding and the tilted expectation against full enumeration.

The script tests finite instances. The reductions, complexity bounds, common-clock count grouping and sampling guarantees are written proofs. The results leave open more general support restrictions, noisy ACK-driven control and the complexity of actual buffered delivery at fixed redraw rates.

## Connected nodes

- Uses [Four ranks witness a strict information loss](../sea/age-rank.md)
- Uses [An age–capacity theorem for scheduled networks with finite storage](../proofs/age-payoff.md)
- Uses [When dated reports determine capacity](../proofs/age-structure.md)
- Enables [Stress tests for delayed feedback and occupancy histories](../oracles/tree-remote.md)
- Enables [What was checked in the local feedback cycle](../oracles/tree-audit.md)
- [Research index](../../INDEX.md)
