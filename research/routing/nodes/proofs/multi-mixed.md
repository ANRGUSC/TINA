---
id: "proof-multi-mixed"
title: "Which delays actually cost throughput?"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-16"
depends_on: ["proof-multi-cross", "proof-aged-graph", "proof-matching-held", "proof-spare-circuits"]
enables: ["oracle-multi-audit", "friction-age-circuit", "oracle-age-census", "oracle-age-literature", "proof-age-structure", "proof-age-refresh", "anchor-age"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/MultiMixed.lean", "theorems": ["Routing.MultiMixed.combine", "Routing.MultiMixed.criterion", "Routing.MultiMixed.witness", "Routing.MultiMixed.fair", "Routing.MultiMixed.order", "Routing.MultiMixed.optimal", "Routing.MultiMixed.reveal", "Routing.MultiMixed.diminishing"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/multi_mixed.py", "command": "python scripts/experiments/multi_mixed.py", "last_exit_code": 0}]}
extension_hooks: ["H75"]
---

# Which delays actually cost throughput?

**Exact test.** Find the minimal sets of relays that cannot all be matched to distinct sources. Call these sets *circuits*. Queue feedback has a strict aggregate capacity advantage over the best held algorithm **if and only if at least one circuit contains two relays with positive scaled report age**. In particular the oldest report can be made arbitrarily older at zero further cost in throughput. The price per delivery can still change.

## Model and decision rule

Use [held matchings](matching-held.md) on any fixed finite bipartite graph, with $d$ usable relays, maximum matching size $M$, one offer per source per slot, unit relay buffers, automatic retries and a final successful drain. At each boundary independently redraw the whole mask with probability $r$, copying otherwise. A redraw gives independent live bits with common probability $0<s<1$. Put $q=1-s$. Use stationary monitoring. Hold one matching for all $b\ge2$ slots of each epoch, with free changes at the boundary. Every selected edge attempts every slot. Both controllers may idle. The held controller receives only reports, remembers its commands and may use independent coins. The queue policy can coordinate on all occupancies every slot. Rates count expected deliveries per traffic slot, prices divide expected total attempts by expected deliveries.

Each report has its own positive integer age $a_i$, fixed during a run. In epoch $n$ the report on relay $i$ gives its live bit at epoch $n-a_i$, including any date before traffic began. Sort by increasing age, breaking ties consistently. As $r\to0$ and $Er\to\infty$, write $\alpha_i=\lim r a_i\in[0,\infty]$ and $z_i=e^{-\alpha_i}$. The case $\alpha_i=0$ still excludes feedback from the current epoch. It describes a delay negligible compared with the mean interval between redraws.

**Optimal held rule for throughput.** Visit reported-live labels from youngest report to oldest. Then visit reported-dead labels from oldest to youngest. Keep a label whenever the accumulated labels can still be covered by some matching. Rematching sources as the list grows is permitted. Install a matching covering the final set. No posterior or change detector is needed. The result is exact for expected live opportunities at finite ages and asymptotically exact for deliveries. A throughput optimizer can spend more attempts than a policy aimed at a lower rate.

## Why one order works without the change date

Write $R(S)$ for the largest matching into $S$, and $X$ for a fresh live set. Let $Y=\mathbb E R(X)$, the [queue capacity](multi-cross.md). In one epoch let $T$ count boundaries since the latest redraw, with $T=0$ for a draw now. Define
$$
 F=\{i:a_i\le T\},\qquad Z=F\cap X,\qquad U=\{1,\ldots,d\}\setminus F .
$$
Use the live set of that latest draw as $X$. It is independent of $T$. Condition on the redraw dates, the full report history and the controller's private coins. The bits in $F$ are current. Every report on a label in $U$ predates the latest redraw. Its current bit still has probability $s$ of working, independently of all the others in $U$. Conditioning on redraw dates here only bounds live opportunities.

For a chosen set $A$ the conditional mean live count is
$$
 q|A\cap Z|+s|A\cap(Z\cup U)|\le q R(Z)+sR(Z\cup U).
$$
For **every possible $T$**, both $Z$ and $Z\cup U$ are prefixes of the stated order. Indeed the older unknown reports occur between the known live and known dead ones. [Matching augmentation](spare-circuits.md) makes every greedy prefix maximal and therefore of maximum size in that prefix. The same rule attains both terms simultaneously, even without being told $T$. Across constant stretches the discrepancy between actual admissions and selected live opportunities is bounded per relay by one blocked admission and one opening slot occupied on recovery. Thus the throughput error is $O(d(r+1/E))$ uniformly over algorithms.

## The exact delay law

Define a value for observing the current bits of a deterministic subset $F$,
$$
 L(F)=\mathbb E_X\big[qR(X\cap F)+sR((X\cap F)\cup F^c)\big] .
$$
For $F_i=\{1,\ldots,i\}$ let $w_i=L(F_i)-L(F_{i-1})$. The optimal limiting held rate is
$$
 \boxed{H=sM+\sum_{i=1}^d z_i w_i},\qquad
 Y-H=\sum_i(1-z_i)w_i .
$$
Indeed at finite ages the exact live opportunity maximum is the same sum with $(1-r)^{a_i}$ in place of $z_i$, by telescoping the prefix and taking $\Pr(T\ge a_i)$. Ties have equal multipliers, so their internal order is immaterial. The common-age result follows since $\sum_iw_i=Y-sM$.

For control paths of lengths $D_i$ with $\ell$ epochs per hop, use $\alpha_i=\lim r\ell D_i$. Holding the ordering fixed, another $\log 2$ scaled units of delay halve that label's throughput contribution. At common delay this halves the whole gain over $sM$. The coefficients depend on the graph and ordering, so one cannot just average the ages. For a single oldest label $w_d=0$.

**Diminishing returns.** Write $\Delta_i(A)=R(A\cup\{i\})-R(A)$. For any $i\notin F$, let $B=X\cap F$ and $D=F^c\setminus\{i\}$. Conditioning on whether $i$ works gives
$$
 L(F\cup\{i\})-L(F)=sq\,\mathbb E[\Delta_i(B)-\Delta_i(B\cup D)].
$$
A rank increment is zero or one. If it is zero it stays zero as the set grows, by extending a basis. Thus each weight is nonnegative. As $F$ grows without $i$, couple by the same $X$. The set $B$ grows and $B\cup D$ shrinks. The gain can only decrease. In other words, the capacity value of selecting reports to make current is monotone submodular. This is a statement about throughput only.

## Proof of the circuit criterion

For fixed observed $F$, an unobserved pair $i,j$ in a circuit $C$ forces positive loss. Fix observed live labels to $C\cap F$. Any matching omits some $x\in C$. Choose $t$ from $i,j$ distinct from $x$. The mask $C\setminus\{t\}$ preserves all observations and can be fully served by minimality of $C$. The chosen matching misses at least one live label on it. Conditional on the date, the probability of these observed bits times the conditional probability of that completion is $s^{|C|-1}q^{d-|C|+1}$, independent of which omission was selected. This reasoning holds for each older history and coin outcome. Hence if $\alpha_*=\min(\alpha_i,\alpha_j)>0$,
$$
 Y-H\ \ge\ (1-e^{-\alpha_*})s^{|C|-1}q^{d-|C|+1}>0.
$$

Conversely suppose no two labels of positive scaled age lie in a common circuit. Use just the reports with scaled age zero. They all agree with the current bits with probability tending to one. Take a basis $B$ of their live labels and include **every** remaining unreported label that is individually matchable together with $B$. The union is matchable. Otherwise a minimal obstruction would have to contain at least two of these remaining labels. On every completion the omitted observed successes and the excluded unreported labels are already spanned by $B$. The live part of the chosen set therefore has full live rank. This achieves $Y$. Sharing a source does not imply sharing a circuit. With source neighborhoods $\{0,1,2\}$ and $\{2\}$, relays zero and two share a source. The only circuit is $\{0,1\}$.

## Simultaneous gains when some reports remain fast

Define the mean informed live rank
$$
 I=\lim \mathbb E R(Z)=s\sum_i z_i\,\mathbb E\Delta_i(X\cap F_{i-1}).
$$
The equality follows by the same prefix telescoping. Then $H\le sM+qI$. Put $C_0=2+q/s$. At a required rate $0<\rho<H$ every eligible held algorithm has limiting inferior price at least
$$
 P_{\rm mix}=C_0+\frac qs\max(0,1-I/\rho).
$$
To see this, let $u$ be the mean number of selected unknown labels per slot. Their expected live contribution is $su$, and their expected blocked selections are $qu$. At most one first hop per blocked relay per constant stretch can enter. Thus $y\le I+su+o(1)$ and rejections cost at least $qu-o(1)$ per slot. The [occupancy bound](matching-held.md) gives attempts at least $C_0y$ **plus** rejections, up to vanishing error. Here one must return to the actual policy with positive report ages. A policy given current redraw flags in advance would violate the independence used in that bound.

If $H<Y$ and $Q(H)<P_{\rm mix}$, continuity of the [queue price](multi-cross.md) lets one policy beat both held benchmarks. A directly checkable sufficient condition for the price inequality is **$I<s\rho$**. Indeed
$$
 Q(H)-C_0\le\frac{q}{s^2}\frac{H-sM}{H}
 \le\frac{q^2}{s^2}\frac I\rho
 <\frac qs(1-I/\rho).
$$
These are sufficient price conditions. The circuit test for strict capacity loss is exact.

**An entire family.** Take fair bits. Suppose all but at most $M/4$ labels have $\alpha_i\ge\log 16$. Assume $Y\ge5M/8$ and require $3M/8$ deliveries per slot. Then
$$
 I\le\tfrac{15}{16}\tfrac M8+\tfrac1{16}M=\tfrac{23M}{128},
 \qquad H\le\tfrac{151M}{256},\qquad P_{\rm mix}\ge169/48 .
$$
Indeed until the elapsed scaled time reaches $\log16$ only the fast labels can contribute to $I$. A queue policy attaining $5M/8$ costs at most $17/5$ by the capacity mixture. At $Y=5M/8$ one can use a rate just below capacity to retain slack. The held floor is feasible since $H\ge M/2$. This includes every graph admitting $M$ disjoint pairs of alternative relays on distinct sources, since one live relay per pair already gives $3M/4$ in expectation. The constants apply after taking the limit at each fixed graph.

## Reproduce a graph

The [calculator](../../scripts/experiments/multi_mixed.py) accepts one neighborhood bit mask per source, with relay zero the low bit. Supply the survival factors $e^{-\alpha_i}$ as fractions in label order. Optional `--reports` is a bit mask of reported-live labels. It returns a throughput-maximizing relay set. The age order breaks ties by increasing index. The reported-dead pass reverses that order. Use the actual age order for the finite live-opportunity result. The calculation enumerates subsets, so it is intended for small inputs.

```sh
python scripts/experiments/multi_mixed.py --graph 7 7 --survival 1 1/2 0 --reports 1
python scripts/experiments/multi_mixed.py --graph 255 255 255 255 --survival 1 1/16 1/16 1/16 1/16 1/16 1/16 1/16 --floor 3/2
```

For the first command, the weights are $1/4,1/8,0$ and $H=21/16$. With only relay zero reported live, the chosen pair is zero and two. A false `certifies_joint_gain` on a requested floor means that this sufficient test did not certify the comparison.

[MultiMixed.lean](../../lean/Sea/MultiMixed.lean) verifies the order of the three conditional groups, simultaneous optimality given the two prefix bounds, the rank increment identity and the diminishing difference. It proves the circuit witness and the converse feasibility criterion for hereditary families with minimal obstructions. The theorem `fair` checks the final rate and price inequalities from the displayed bounds. Matching augmentation, the observation laws, the probability and occupancy estimates and the limits are mathematical arguments.

## Independent checks of the mixed ages

The [exact replay](../../scripts/experiments/multi_mixed.py) enumerates
193 distinct labelled matching menus on one to five usable relays with
at most three sources. For $s=1/3,1/2,2/3$ it scores each matching on
every completion of each observed live set, then maximizes **after**
averaging over the unobserved bits. All 9,092,904 completion and action
pairs give the stated rank formula after this maximization. The circuit
criterion agrees in 16,590 cases, with strict loss in 11,313. The code
also checks 506,604 submodularity inequalities and all 40,659 one-label
marginals against the probability that the label raises the observed
rank but ceases to do so on adding the other unknown labels, times $sq$.

For survival factors in $\{0,1/16,1\}$ the replay tests 122,049 age
profiles counting menus and success laws. It verifies that the two sets
$Z$ and $Z\cup U$ in each layer are prefixes of one order on every report,
then checks greedy attainment of rank on every prefix of every permutation.

For fair $K_{4,8}$ with one survival factor $1$ and seven factors
$1/16$, there is also a direct check using the ordinary reports.
The fast bit stays visibly unchanged over the slow reporting interval
with probability $1/4$. On this event the chance of no redraw is $1/4$,
so a slow live report has posterior $5/8$ and a slow dead report $3/8$.
After a visible change both posteriors are $1/2$. Maximizing over the
matchings gives $H=(15/16)L(F_1)+(1/16)L(F_8)=2381/1024$ with $L(F_1)=9/4$ and $L(F_8)=221/64$. The two layers give $I=701/1024$.
At floor $3/2$ the held price bound is $5443/1536$. Periodic scans of all eight relays
followed by service on a live basis give $(y,f)=(221/64,4)$. Mixing it with a fixed basis at $(2,2)$, using
the scan policy with probability $32/93$, gives $y=5/2$ at price
$286/93<17/5$.

## Connected nodes

- Uses [A joint advantage before one mean redraw interval on any matching graph](multi-cross.md)
- Uses [A graph scaling law for stale reports](aged-graph.md)
- Uses [The full cost and delivery boundary for a held matching on any bipartite graph](matching-held.md)
- Uses [One spare on a graph](spare-circuits.md)
- Enables [Independent replay of the shared and mixed observations](../oracles/multi-audit.md)
- Enables [The circuit test suffices for every deletion-closed family](../friction/age-circuit.md)
- Enables [When can one choice serve every completion?](../oracles/age-census.md)
- Enables [Which parts of the age and feedback results follow from prior work?](../oracles/age-literature.md)
- Enables [When dated reports determine capacity](age-structure.md)
- Enables [Which reports should be refreshed?](age-refresh.md)
- Enables [A conflict, a silent entrance and a masked change](../../anchors/age.md)
- [Research index](../../INDEX.md)
