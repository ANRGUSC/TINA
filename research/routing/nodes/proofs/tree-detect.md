---
id: "proof-tree-detect"
title: "How many failures before the first switch?"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["anchor-tree", "oracle-tree-literature"]
enables: ["friction-tree-detect", "oracle-tree-oracle"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/TreeDetect.lean", "theorems": ["Sea.TreeDetect.firstHit_eq", "Sea.TreeDetect.reflected_work", "Sea.TreeDetect.matched_alarm", "Sea.TreeDetect.matched_next", "Sea.TreeDetect.estimator_matches", "Sea.TreeDetect.countMiss_eq", "Sea.TreeDetect.queue_matches_failures", "Sea.TreeDetect.backlog_example", "Sea.TreeDetect.hitting_equations", "Sea.TreeDetect.hitting_unique", "Sea.TreeDetect.credit_identity", "Sea.TreeDetect.bellman", "Sea.TreeDetect.delay_bound", "Sea.TreeDetect.join_bound", "Sea.TreeDetect.tree_bound", "Sea.TreeDetect.bounded_of_no_excess", "Sea.TreeDetect.four_pow_mod_three", "Sea.TreeDetect.finite_lower", "Sea.TreeDetect.matched_run", "Sea.TreeDetect.backlog_growth", "Sea.TreeDetect.ratio_unbounded"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/tree_detect.py", "command": "python scripts/experiments/tree_detect.py", "last_exit_code": 0}]}
extension_hooks: ["H87"]
---

# How many failures before the first switch?

**Target 3, rung 3.** With an ACK probability falling from $3/4$ to $1/4$, allow one false alarm per 20 good-link attempts on average. The least possible worst conditional mean is **$7/3$ failed attempts** after the drop. A reflected statistic and some one-attempt estimators attain it. [A physical backlog](../friction/tree-detect.md) can spend five at that same false rate. A geometric change prior and a deadline give a different optimum.

## What the first switch measures

Use the [direct specialization](../sea/tree-model.md) with two sink edges, no broadcasts and one attempt per frame. The incumbent starts at cost 10 with empty counters. The other edge has known probability $1/2$ and cost 20. Before the first switch it produces no observations. Each sender hears only its selected edge's immediate binary ACK $X_i$. Every draw is conditionally independent given the change time. The incumbent's probability is $p$ before attempt $\nu$ and $q$ starting at $\nu$, with $0<q<1/2<p<1$. No announcement accompanies the drop. This is a single change on one link with a fixed alternative. Neither a common redraw clock nor a slow-change limit is used.

Stop after $T\ge1$ observations and leave for attempt $T+1$. Include the triggering attempt, any cap drop and all pre-switch packet replacements. Fixed $K=5$, five initial offers then one each frame keep the decision backlog at five for any positive integer retry cap $R$. Overflow discards arrivals. A cap drop removes the packet and leaves the estimator intact. For the local queue sender with $V=2$, both downstream backlogs are known zeros and the alternative has positive weight. Comparing weights reduces exactly to choosing the lower ETX, with ties for the incumbent. Thus this **actual local rule** is the zero-margin tree up to first switch. No free remote queue information enters. A queue threshold below is a separate detector.

Count $(T-\nu+1)^+$ exposed attempts. Given the pre-change history, their expected number times $1-q$ equals the expected number of failures on them. Indeed $\{T\ge i\}$ is decided before $X_i$, so condition on the past and sum over $i\ge\nu$. This conversion survives censoring and random change times. It does not price wall-clock holds, packet delivery or later returns.

## Direct calculation for any integer window

Keep the live state $(e,n,s)$ of [the estimator](../../scripts/experiments/tree_kernel.py). For each ACK bit update the counts, then at $n\ge W$ use $\lfloor10n/s\rfloor$ for $s>0$. For zero successes use $10n$ and retain both counts, or use the fixed failure sample and clear them. All other completed windows clear both counts. Blend by $\lfloor((10-g)e+gz)/10\rfloor$, $\lambda=g/10$. Absorb when $e>20+\theta$. The phase and any retained failure streak matter even on the change attempt.

For $g>0$ the live graph is finite. We have $10\le e\le20+\theta$. In retained mode a live all-failure update at count $n\ge W$ has $gn\le e$ after blending. In fixed mode the counts always stay below $W$ between attempts. Gain zero never leaves. Write $P_x$ for the substochastic transition matrix on reachable live states under ACK probability $x$. Solve
$$
 t_x=\mathbf1+P_x t_x .
$$
If every state can reach the alarm, a common positive chance of absorption in a bounded number of steps gives the unique finite solution. Otherwise a closed live class is reachable and the start mean is infinite. The support is identical for all interior probabilities. With initial unit row $u$, the no-change mean run length is $u t_p$. Its reciprocal is the false-switch rate under independent immediate restarts on a good link. For a drop at $k$, the probability of an earlier alarm is $1-uP_p^{k-1}\mathbf1$. The unconditional mean failures after that drop are $(1-q)uP_p^{k-1}t_q$ in the finite case. Divide by survival to condition on reaching the change. The worst conditional mean delay over live histories is $\max_s t_q(s)$, since each reachable finite prefix has positive pre-change probability.

Here and below $p=3/4,q=1/4$. Values are rounded from [exact rational calculations](../../scripts/experiments/tree_detect.py). The first delay column starts with an empty estimator history.

| Rule | Good-link mean run | Delay at $\nu=1$ | Worst delay | Worst failures |
|---|---:|---:|---:|---:|
| Retain $W=5,g=1,\theta=15$ | 1,014,059.17 | 41.139 | 44.304 | 33.228 |
| Local with the same estimator, $\theta=0$ | 16,858.44 | 19.046 | 21.907 | 16.430 |
| Fixed $W=2,g=10,\theta=0$ | 32 | 32/9 | 41/9 | 41/12 |
| Fixed $W=1,g=9,\theta=26$ | 20 | 28/9 | 28/9 | 7/3 |
| Cumulative fifth failure | 20 | 20/3 | 20/3 | 5 |

Only the last pair has equal good-link means. The first two each admit a strict improvement on both axes by the reflected rule below, with levels 12 and 8 respectively.

## An exact minimax frontier at attainable run lengths

For integer $h\ge1$ set $S_0=0$, $S_i=(S_{i-1}+1-2X_i)^+$ and $T_h=\inf\{i:S_i\ge h\}$. This is Page's CUSUM in units of $\log 3$. For a stopping time $T$ in the ACK filtration, including any independent private randomization available so far, set
$$
 J(T)=\sup_{k\ge1}\operatorname{ess\,sup}
 E_k[(T-k+1)^+\mid\mathcal F_{k-1}].
$$
$E_k$ puts the drop at $k$ and $E_\infty$ keeps the link good. At each attainable constraint
$$
 E_\infty T\ge\gamma_h=3(3^h-1)-2h,
 \qquad \min J(T)=D_h=2h-1+3^{-h}.
$$
The optimizer is $T_h$, unique up to null histories. The [quickest detection comparison](../oracles/tree-literature.md) explains the criterion and Moustakides' atomless likelihood assumption. We give the discrete proof here. We make no assertion of exactness at intermediate run lengths.

**Attainment.** Starting at $s\le h$, the respective good and bad hitting means are
$$
 a_s=3(3^h-3^s)-2(h-s),\qquad
 d_s=2(h-s)-3^{-s}+3^{-h}.
$$
Substitute into the one-step equations above, with reflection at zero and value zero at $h$. A block of $h$ failures suffices from anywhere. Both means decrease with $s$, so $a_0=\gamma_h$ and $J(T_h)=d_0=D_h$.

**Converse.** Put $L_i=3^{1-2X_i}$, the bad-to-good likelihood ratio, and $Y_i=3^{S_i}$. Then
$$
 Y_i=Y_{i-1}L_i+B_i,\qquad B_i=(1-Y_{i-1}L_i)^+,\qquad B_0=Y_0=1 .
$$
For $U=T\wedge n$ let $M=E_\infty\sum_{t=0}^{U-1}B_t$. For finite $J(T)$,
$$
 J(T)M\ \ge\ E_\infty\sum_{i=0}^{U-1}Y_i .
$$
Indeed weight the conditional delay at $t+1$ truncated to $U$ by $B_t\mathbf1_{\{U>t\}}$. Each survival event $U>i$ for $i\ge t$ uses the likelihood product from $t+1$ through $i$, empty at $t$. Interchange the finite sums. The coefficients sum to $Y_i$ by the displayed recursion. Also
$$
 M\le1+E_\infty\sum_{i=0}^{U-1} b(S_i),
 \qquad b(s)=\tfrac12\mathbf1_{\{s=0\}},
$$
by adding $B_U\ge0$ and conditioning one step ahead.

Write $D=D_h$. Set $\phi(s)=3^s d_s-a_s$ below $h$ and zero thereafter. It is strictly negative below $h$, by comparing the increments $3^s\,2(1-3^{-j})<2(3^j-1)$ for $s<j\le h$ and summing. For every $s$,
$$
 \phi(s)\le 3^s-D b(s)-1+E_\infty[\phi(S_{i+1})\mid S_i=s].
$$
Below $h$ this is equality by the two hitting equations, since reflection contributes $b(s)d_0$. At $h$ equality follows from $\phi(h-1)=-4(3^h-1)/3$. Above $h$ the next potential vanishes. Summing to $U$ and using $\phi(0)=D-\gamma_h$ gives
$$
 (J(T)-D)M\ge E_\infty U-\gamma_h-E_\infty\phi(S_U).
$$
If $E_\infty T=\infty$, this forces $J(T)>D_h$ for every $h$, precluding finite $J$. Otherwise pass to the limit by boundedness of $\phi$ and $1\le M\le1+E_\infty T/2$. At the constraint, $J\ge D$. Equality forces $E_\infty T=\gamma_h$ and $S_T\ge h$ almost surely. Thus $T\ge T_h$ with equal mean, which proves uniqueness. This proof also bounds failures by multiplying by $3/4$.

## Exactly which integer estimators attain it?

The following list is exhaustive at these $\gamma_h$, with initial cost 10, competitor cost 20, strict nonnegative integer margin, failure sample 50 in fixed mode and integer gains $0\le g\le10$. All matches have **fixed mode and $W=1$**.

| Level | Gain $g$ | Allowed margins $\theta$, inclusive ranges |
|---:|---|---|
| 1 | 3 through 10 | $0$ through $4g-11$ |
| 2 | 4, 5, 6, 7, 8, 9 respectively | 13–14, 16–19, 18–22, 20–25, 23–27, 26–28 |
| 3 | 4 | 19–20 |
| 4 and above | none | none |

By uniqueness it suffices to test identical stopping times on every finite ACK word. Retention fails on the all-failure prefix of length $h$ and its version ending in an ACK. If $h<W$ there was no update. Otherwise the last sample is $10h$ in **both** cases, while only the first word should stop. Fixed $W>1$ cannot stop at both $h$ and $h+1$ on all failures and on one ACK followed by $h$ failures, since it only updates at multiples of $W$.

For fixed $W=1$, $e\le50$ excludes $\theta\ge30$. The [finite product check](../../scripts/experiments/tree_detect.py) takes each remaining positive gain and margin, finds the first all-failure alarm as the only candidate $h$ (a repeated state rules it out), then explores both possible bits from each newly reached pair $(e,S)$. A mismatched stopping edge rejects the pair of rules. Exhaustion certifies equivalence by induction. For example, at $g=9,\theta=26$, costs 10 and 13 move to 46 on failure or 10 on success. Cost 46 moves to 49 on failure or 13 on success. Only two consecutive failures alarm.

## A deadline and a geometric prior

Now draw $\nu$ with fixed hazard $\rho$ before each attempt while still good, starting before attempt one. Use $H=10$ attempts. $T=H$ means no switch in the experiment. Minimize mean post-change failures $F=(1-q)E[(T-\nu+1)^+]$ subject to $A=\Pr(T<\nu,T<H)\le\alpha$. A false switch is judged when the decision is made. This is a probability per trial, distinct from a renewal rate. The inclusive delay and mandatory first attempt specify our convention.

**Exact dynamic program.** At a live prefix of length $t$ use its joint masses $u,v$ with the link still good or already bad. Start at $(1,0)$. Return the lower convex chain of achievable pairs $(A,F)$ contributed below that prefix. At $H$ return $(0,0)$. An alarm for $0<t<H$ costs $(u,0)$. To continue set $a=(1-\rho)u,\ b=v+\rho u$. Add $(0,(1-q)b)$ and one point from each child chain at
$$
 ((1-p)a,(1-q)b),\qquad (pa,qb).
$$
Take the decreasing lower convex hull of this sum and any available alarm point. Conditional plans can be chosen independently for the two outcomes. Linear costs add across disjoint prefixes and independent mixing fills the convex hull. Induction proves the frontier for all randomized causal plans. Interpolate neighboring vertices at the budget, or use the last vertex if the budget is slack. This yields a proved finite optimum without assuming a deterministic threshold hits the prescribed probability.

At $\alpha=1/10$, each restricted column also permits an initial mixture, with the same false probability. The window family searches $W=1,\ldots,5$, both modes, $g=0,\ldots,10$ and $\theta=0,\ldots,30$, totaling 3,410 settings. The other two families mix levels 1 through 10 of the reflected and cumulative counts. Larger levels are equivalent to censoring. Entries are failures, so multiply by $4/3$ for mean exposed attempts.

| Hazard | Optimum | Window | Reflected | Cumulative | Window endpoints $(g,\theta)$ | Weight on second |
|---:|---:|---:|---:|---:|---|---:|
| 1/32 | 0.665213 | 0.671749 | 0.681130 | 0.783451 | (5,22), (5,21) | 0.565023 |
| 1/8 | 1.686127 | 1.712566 | 1.774107 | 1.947286 | (5,20), (2,5) | 0.886571 |
| 1/4 | 1.783141 | 1.792992 | 1.804728 | 1.972017 | (2,4), (5,15) | 0.942217 |

The displayed representatives all have fixed $W=1$. At $\rho=1/8$ even the minimax level two detector spends 1.285551 failures at its own $A=0.187105$ against the finite optimum 1.271294. Changing the criterion matters. These comparisons establish no universal gap bound for window tuning.

**Checks and scope.** [The executable](../../scripts/experiments/tree_detect.py) independently scores all 676 mandatory-start pure stopping trees for $H=4,\rho=1/8$ against the recursion. It checks hitting equations and Bellman inequalities through level 12, and all 512 nine-bit prefixes with a padded tenth turn against the [packet simulator](../../scripts/experiments/tree_sim.py) for three settings and caps 1 and 30, plus the [physical counter](../friction/tree-detect.md). Four longer traces check the pinned rule crossing at attempt ten on both a failure and an ACK after nine failures. Exact fractions are in the JSON. General stopping arguments above are written proofs. The results concern local ACKs at fixed loss probabilities, with no claim for arbitrary clocks, idle service, or an end-to-end delivery optimum. See [prior work](../oracles/tree-literature.md) for Page, Lorden, Moustakides and Shiryaev.

**Lean boundary.** [TreeDetect](../../lean/Sea/TreeDetect.lean) checks the level-two estimator on every finite ACK word, the reflected work and physical counter recursions, the level-two hitting equations and Bellman inequality, and a finite deterministic stopping-tree lower bound. It proves unbounded ratio for the closed formulas. The infinite-horizon randomized stopping theorem, probabilistic derivations and finite Bayes optimization are outside that formalization.

## Connected nodes

- Uses [Five checks on a collection tree](../../anchors/tree.md)
- Uses [What CTP, BCP and quickest detection already establish](../oracles/tree-literature.md)
- Enables [A packet backlog can spend arbitrarily more failures than CUSUM](../friction/tree-detect.md)
- Enables [Independent checks on local feedback and the crossover](../oracles/tree-oracle.md)
- [Research index](../../INDEX.md)
