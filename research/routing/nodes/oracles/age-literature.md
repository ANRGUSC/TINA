---
id: "oracle-age-literature"
title: "Which parts of the age and feedback results follow from prior work?"
state: "S3"
track: "oracle"
status: "partial"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-multi-mixed", "proof-return-flag"]
enables: ["proof-age-structure", "proof-age-refresh", "oracle-age-audit", "oracle-tree-literature", "proof-tree-fix", "proof-tree-ack", "proof-tree-clk"]
refuted_by: []
artifacts: {"lean": [], "python": []}
extension_hooks: []
---

# Which parts of the age and feedback results follow from prior work?

**The static circuit criterion has a direct precedent.** Merino and Soto characterize exactly which weights to reveal to guarantee an optimal matroid basis. Their binary case gives the same circuit test as [mixed ages](../proofs/multi-mixed.md). The routing argument has to show which completions survive an entire delayed history, how often each age matters and when a live opportunity becomes a delivery.

**The feedback comparison has a different benchmark.** In [the notification theorem](../proofs/return-flag.md) both senders see occupancies before offers. One also learns **after the first slot** whether a redraw took place. A draw need not visibly change a bit. The closest comparisons below involve acknowledgements, delayed reports on every channel or a budget for sampling queues. I found no implication of the notification premium from those results. This is a bounded search, with no claim of priority.

## What the static theory already gives

### Common optimal actions and circuits

Fix a report history and let $X$ be the live set, $A$ an action and $R(X)$ the best possible live count. The value of learning $X$ is

$$
\mathbb E R(X)-\max_A\mathbb E |A\cap X|
=\min_A\mathbb E\big[R(X)-|A\cap X|\big],
$$

with both expectations conditional on that history. This is the Jensen gap for a maximum of linear payoffs. Every regret inside the expectation is nonnegative. Zero means a single action wins on the entire conditional support, allowing ties. This is precisely [Michel De Lara and Olivier Gossner (2020), Proposition 3.1, equation (3.2a)](https://gossner.me/assets/papers/payoffs-beliefs-duality-and-the-value-of-information.pdf), with the added information revealing the state. Applying the same proposition to two levels of reports tests the value of remembering older observations.

For matroids, extend any action to a basis since all live rewards are nonnegative. On bases of size $M$, maximizing live count is minimizing the sum of costs $1-X_i$. Consider revealing the labels in $F$ with every initial uncertainty set equal to $\{0,1\}$. With full support, a common optimizer after **every** answer on $F$ is exactly a feasible query in [Arturo I. Merino and José A. Soto (2019), full version, Lemmas 4.13–4.14 and Theorem 4.15](https://arxiv.org/pdf/1904.11668#page=13).

* No element has an intermediate possible cost. Their mandatory core is empty and the minor used to test a pair is the original matroid.
* Their witness edges are exactly the pairs lying in a common circuit. Feasible queries cover all those edges. Equivalently, at most one element per matroid component may remain unobserved. Isolated loops and coloops need no query.
* Corollary 4.16 also settles the cheapest full recovery with nonnegative query costs. Among stale labels in each component leave a most expensive one unqueried, if any. Corollary 4.18 states the graphic special case. The general theorem supplies the matroid result.

For a hereditary menu, join a pair whenever one changes the other's rank increment on some background. This is the **dependency graph** of [Uriel Feige and Rani Izsak (2013), Definitions 2.6 and 2.9](https://www.wisdom.weizmann.ac.il/~feige/mypapers/SupermodularDegree.pdf), including both signs. If the stale set contains no edge, the restricted rank is modular. The routing proof must construct **one action** attaining that modular function and verify support under the hidden clock. A related shortcut checks a proposed action. The worst completion makes its stale labels dead and every other stale label live. This is the maximization form of the interval regret corner in [Alfredo Candia-Véjar, Eduardo Álvarez-Miranda and Nelson Maculan (2011), Proposition 2.1](https://www.numdam.org/article/RO_2011__45_2_101_0.pdf). Missing support can rule out that corner.

### The age formula and refresh guarantees

[Jack Edmonds (1971), statements (18) and (52)–(53)](https://deltadbu.github.io/UCAS_algorithm_course/Lectures/Edmonds1971.pdf) gives weighted matroid greedy and the prefix rank increments. With current live labels $B$, unknown labels $U$ of common mean $s$ and $q=1-s$, the weights are $1,s,0$. The optimum $qR(B)+sR(B\cup U)$ follows immediately. Mixed ages need one order realizing **both** prefixes for every possible last redraw, without observing its date.

Let $L(F)$ be expected optimal service after revealing $F$. Write $X$ for an independent Bernoulli draw. Then

$$
L(F)=q\,\mathbb E R(F\cap X)+s\,\mathbb E R\big(E\setminus(F\setminus X)\big)
$$

on ground set $E$. For fixed $X$ both terms are submodular in $F$ by rank submodularity, restriction and complementation. Averaging preserves this and extra observations can be ignored. Once the random current set is a nested prefix with inclusion probabilities $z_i$, the formula for $H-sM$ is the Lovász extension of $L-L(\varnothing)$ at $z$. See [Francis Bach (2013), Definition 3.1 and Proposition 6.4](https://arxiv.org/pdf/1111.6453). This identification alone cannot justify replacing a hidden date by a revealed one.

For $k$ unit-cost refreshes decided in advance the greedy factor $1-(1-1/k)^k$ on **gain above baseline** is [Nemhauser, Wolsey and Fisher (1978), Theorem 4.2](https://thibaut.horel.org/submodularity/papers/nemhauser1978.pdf). [Yiling Chen and Bo Waggoner (2016, full version §4.1, Theorems 4.1.1–2)](https://arxiv.org/pdf/1703.08636) give general approximation results for information with diminishing returns and show how arbitrary monotone objectives can arise in signal selection. Independence alone cannot justify diminishing returns. The stronger fixed-set factors here use common independence in the matroid and its dual. Exact marginal evaluation can still be expensive.

### Adaptive queries and the Tutte polynomial

[Federico Ardila and Alexander Postnikov (2010), Propositions 4.10–4.11 and proof](https://fardila.com/Articles/powerideals.pdf#page=15) count the leaves of any deletion–contraction tree that stops with only loops and coloops. At each internal node the tree branches on an element that is neither a loop nor a coloop. A leaf with $i$ coloops and $j$ loops accounts for one copy of $x^iy^j$ in the Tutte polynomial. Its path uses $M-i$ contractions and $n-M-j$ deletions on $n$ elements. Weighting those steps by $st$ and $qt$ gives the generating function of the query count $\tau$ and its independence of the choice among informative queries.

For graphs, [Haya Diwan, Lisa Hellerstein, Sanjeev Khanna and Junkai Song (2026 preprint), Theorem 3.4 and Corollary A.1](https://arxiv.org/abs/2610.40844) explicitly give the path lengths and probabilities in the proof for equal binary laws. They minimize expected queries until a minimum spanning tree is certified. For a hard budget the routing payoff needs one more calculation. Each informative query gains $sq$ conditionally, while querying a loop or coloop gives zero and can be simulated. This turns the same leaf count into $sq\,\mathbb E\min(k,\tau)$ expected gain on a single draw. Sequential inspection in that experiment supplies no policy for detecting a hidden reset.

## Comparison with network and probing models

In the original two-hop comparisons the graph is fixed, sources are saturated, buffers have one place and blocked exits retry. The whole mask redraws with probability $r$ per epoch, with independent bits on each draw. Limiting delivery claims take $r\to0$ and $Er\to\infty$ for $E$ epochs. For mixed ages $s$ is common and the held sender has no service feedback. For notifications, $s_* = \min_i s_i$ allows unequal probabilities. At delivery floor $\rho>0$ the difference in attempts per delivery is at most $1/(s_*\rho)$ for hereditary menus, with equality of **prices** at capacity for matroids.

### 1. Scheduling with delayed channel state

[Lei Ying and Sanjay Shakkottai (2011), Theorem 1](https://users.ece.utexas.edu/~shakkott/Pubs/delayed-NSI.pdf) prove stability for supportable traffic with slack when the largest channel delay is smaller than the smallest queue delay. [Matthew Johnston and Eytan Modiano (2018), equations (3)–(4) and (6)–(7)](https://www.mit.edu/~modiano/papers/CV_J_99.pdf) select a matching maximizing the sum of live probabilities for expected sum throughput with link-dependent delays.

**Mixed ages.** Taking OFF-to-ON and ON-to-OFF probabilities $rs,rq$ gives the single-link belief $s+(x-s)(1-r)^a$ after report $x$ of age $a$. This already orders ON reports young first and OFF reports old first. A matching of edges under interference generally differs from a matroid of matchable relay labels. With a shared redraw clock, changes on other labels can alter full-history beliefs. Simultaneous prefix optimality explains why the order survives on matroids.

**Notifications.** Delayed queue lengths help allocate service in a stability problem. They do not model the additional information in a post-opening redraw flag or the failed attempts accumulated by a resident until recovery. A stability region alone gives no optimal attempt ratio at its boundary.

### 2. Age of information

[Md Kamran Chowdhury Shisher and Yin Sun (2022), Lemma 2 and Theorem 1](https://arxiv.org/pdf/2208.06948) relate minimum prediction loss to the age of a feature. In the exact Markov case the older feature cannot improve Bayes risk. [Tasmeen Zaman Ornee, Clement Kam and Ness B. Shroff (2026 manuscript), Theorems 1–2 and Definition 1](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/7/105895/files/2026/01/INFOCOM_Ornee_camera_ready.pdf) use last observed channel state and its age for scheduling with acknowledgement feedback. Their learning guarantee uses a truncated age space and a Lagrangian benchmark.

**Mixed ages.** Taking loss $R(X)-|A\cap X|$ makes common-age service loss a prediction risk. The data-processing argument gives monotonicity. It leaves the amounts, zero-loss pairs and interaction of unequal ages to the model. A last-state statistic for separately modeled channels does not filter the common redraw history.

**Notifications.** Scheduled transmissions can generate information, as queue observations do here. Regret against a relaxed throughput benchmark does not control extra failures at a specified rate. A learned policy must also meet that rate under the actual law.

### 3. Restless channels and probing by transmission

[Keqin Liu and Qing Zhao (2008 preprint), Corollary 1 and Theorem 4](https://arxiv.org/pdf/0810.4658) give monotonicity of the discounted Whittle index in belief, agreement with myopic ordering for identical arms and average-reward indexability. [Sugumar Murugesan, Philip Schniter and Ness B. Shroff (2012), Proposition 5 and equations (25)–(27)](https://phil-schniter.web.app/pdf/tit12_sched.pdf) compare delayed feedback from one scheduled user to equally delayed reports on all users.

**Mixed ages.** With $d$ identical independent channels, fixed report age $a$ and one choice, their all-user formula becomes exactly
$s+(1-r)^a[1-q^d-s]$
under the transition mapping above. This is the common-age rank-one opportunity law. Their ordinary feedback policy attains the all-user sum capacity for two users. The formula does not settle unequal report ages on a shared clock.

**Notifications.** Their extra signal reports old channel values. A flag reveals only whether a draw occurred. A close resource comparison is [Wenzhuo Ouyang, Atilla Eryilmaz and Ness B. Shroff (2015 version), Lemma 1, Proposition 1 and Corollary 1](https://arxiv.org/pdf/1206.1634). A weighted index threshold optimizes saturated service with an average transmission budget, and the corresponding service and stability regions agree in closure. Here a failed attempt commits the buffer to further attempts outside the admission decision. The one-hop budget and feedback comparison cannot price those retries.

### 4. Stochastic probing and the price of information on matroids

[Adamczyk, Sviridenko and Ward (2014 version), Theorems 1–2](https://arxiv.org/pdf/1310.4415) approximate monotone submodular and linear rewards under matroid constraints on probes and accepted items. Active probes must be accepted. [Sahil Singla (2018), Theorem 1.2 and its matroid corollary](https://arxiv.org/pdf/1711.00405) optimizes weighted matroid selection after paid inspections, with selection restricted to inspected items.

**Mixed ages.** An unknown label can still be scheduled and a revealed success can be omitted. [Ziv Scully and Laura Doval (2025 version), Theorem 5.4 and Table 5.1](https://arxiv.org/pdf/2410.19011) allow uninspected choices and give a $4/3$ approximation for minimum-cost bases. With costs $1-X_i$ and a prescribed inspected set the expected terminal cost is $M-L(F)$. A ratio for total cost including inspection gives no such ratio for incremental service under a hard cap.

**Notifications.** [Gupta, Jiang, Scully and Singla (2019), Theorem 3.1 and Corollary 3.1](https://ziv.codes/gupta_markovian_2019/gupta_markovian_2019.pdf) obtain optimal matroid algorithms when payments advance individual Markov chains toward terminal rewards. On a fresh draw, testing bits adaptively resembles inspection. The redraw here also changes untouched labels, and a failure creates future retry costs that depend on later draws. The inspection price cannot be identified with the value of learning a redraw date.

### 5. Load balancing with stale queue information

[Xingyu Zhou, Ness Shroff and Adam Wierman (2020), Theorems 1–2](https://arxiv.org/pdf/2002.08908) give sufficient conditions for throughput optimality with stale local queue estimates. A bias toward shorter estimated queues and a uniformly positive conditional chance of updating each estimate are central. Stronger, load-uniform conditions give heavy-traffic delay optimality.

**Mixed ages.** These estimates concern queues changed by dispatch decisions. The delayed bits in the routing theorem concern exogenous service availability. Positive recurrence under a refresh condition does not imply zero opportunity loss at a fixed vector of channel ages.

**Notifications.** [Mark van der Boor, Sem Borst and Johan van Leeuwaarden (2020 preprint), Theorems 1–2](https://arxiv.org/pdf/2012.08357) bound admissions under dispatcher-initiated queue sampling and a strict queue limit. With unit exponential servers, limit one and probe rate $\delta$ per server, the bound is $\delta(1-e^{-1/\delta})$, attained up to offered load in the many-server limit. This directly prices information acquisition. The notification theorem grants occupancy reads for free, keeps the graph fixed and charges transmission attempts. The two resource units and limits must be kept separate.

## Routes, shared buffers and limits of this search

[Allen Chang and Eyal Amir (2007), §2, equation (1)](https://eyalamir.ai/wp-content/uploads/2023/01/reachability-UAI07.pdf) model path success by conditionally independent edges given a finite hidden state. The sum of products follows with the redraw layer as that state. Computing its posterior from dated reports and proving that buffered service tracks whole-path success require separate arguments. Their Theorem 3.1 on general mixtures does not establish hardness for nested age layers.

For a finite directed graph of buffer states at fixed mask, negate rewards and apply [Richard Karp (1978), minimum cycle mean theorem](https://courses.e-ce.uth.gr/CE664/papers/Timing/Karp-min-cycle-mean.pdf) on reachable cyclic components. Removing cycles leaves a bounded simple path. Repeating a best reachable cycle attains the limiting average. The existence of a single implementable schedule optimal across indistinguishable masks requires a separate check.

The search covered public papers and preprints indexed by the web and arXiv, including uncertainty areas, binary spanning-tree identification, value of information, hidden-state reliability, aged channel beliefs, acknowledgement feedback and sparse queue updates. Theorem numbers refer to the linked versions. The review compares statements and reductions. It does not independently verify the published proofs or establish that an equivalent result is absent under different terminology. In particular, the notification estimate cannot be extrapolated to a sender observing the current mask before it acts.

## Connected nodes

- Uses [Which delays actually cost throughput?](../proofs/multi-mixed.md)
- Uses [How much can perfect change notifications save on an arbitrary graph?](../proofs/return-flag.md)
- Enables [When dated reports determine capacity](../proofs/age-structure.md)
- Enables [Which reports should be refreshed?](../proofs/age-refresh.md)
- Enables [What was checked in the age and feedback cycle](age-audit.md)
- Enables [What CTP, BCP and quickest detection already establish](tree-literature.md)
- Enables [Which delays cost deliveries through finite buffers?](../proofs/tree-fix.md)
- Enables [The value of delayed path receipts on independent link clocks](../proofs/tree-ack.md)
- Enables [Independent clocks let queues approach live service](../proofs/tree-clk.md)
- [Research index](../../INDEX.md)
