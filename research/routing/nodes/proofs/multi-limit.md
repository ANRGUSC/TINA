---
id: "proof-multi-limit"
title: "A convergent finite optimization for arbitrary queue histories"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-multi", "proof-matching-queue"]
enables: ["proof-multi-cross", "proof-multi-graph", "causeway-multi", "proof-return-frontier", "proof-return-flag"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/MultiBlock.lean", "theorems": ["Routing.MultiBlock.decode", "Routing.MultiBlock.Trial.retain", "Routing.MultiBlock.Trial.replay", "Routing.MultiBlock.Trial.repeatTrial", "Routing.MultiBlock.Trial.reports", "Routing.MultiBlock.Trial.lastHistory", "Routing.MultiBlock.Trial.quietCopy", "Routing.MultiBlock.Trial.oneChange", "Routing.MultiBlock.Trial.excess", "Routing.MultiBlock.stay", "Routing.MultiBlock.clock", "Routing.MultiBlock.counts", "Routing.MultiBlock.geometric", "Routing.MultiBlock.clockScale", "Routing.MultiBlock.rare", "Routing.MultiBlock.budget"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/multi_limit.py", "command": "python scripts/experiments/multi_limit.py", "last_exit_code": 0}]}
extension_hooks: ["H72"]
---

# A convergent finite optimization for arbitrary queue histories

On **every fixed finite bipartite graph**, the attainable delivery and failure region has a unique limit as redraws become rare and the number of redraws grows. A sequence of finite optimizations with explicit error bounds gives the whole limit. This works even for correlated exits and nonuniform success probabilities. The approximation can be large. The [more economical certificate](multi-graph.md) uses far fewer states when its return condition holds.

Use the [matching queues](matching-queue.md) with free changes. Remove isolates, keep $d\ge1$ usable labels and let $b\ge2$ be fixed. Start empty, with one offer per source per slot. Match a subset of the vacant relays, then test every occupied relay including new admissions. A success clears its queue and a failure stays. The controller observes queues and remembers its actions. Each later epoch redraws the whole mask independently with probability $r$ or keeps it. There is no visible redraw flag. The initial mask and each redraw have the same arbitrary distribution. Each label works with marginal at least $s>0$.

A rejection can always be skipped and simulated internally. Restrict to rejection-free policies and use **admissions** $y$ and failed exits $f$ per slot, averaged in expectation. Admissions are exactly deliveries including the final drain. Attempts are $2y+f$. Both coordinates are in $[0,d]$. Independent initial coins make each region convex.

## A finite experiment that prices a long stretch

For an integer $k\ge2$ put $p=1/k^2$ and $N=k^3$. Construct a game with $N$ rounds.

* Give the sender the old mask just before the first possible flag, sampled from the fresh law, and empty queues.
* At the start of each round permit a free sequence of observations on the **old mask**. Querying a vacant label tells its bit and leaves it occupied if it fails. These interventions do not contribute a reward. All existing residents are blocked. At most $d$ different labels need be queried, as repeated outcomes can be simulated internally.
* With independent probability $p$ redraw the mask, without telling the sender. Play one ordinary $b$-slot epoch and count its two per-slot payments. Retain the resulting queues and history.

Denote the region of average expected payments by $A_k$. This is the convex hull of a finite list of points. For a given direction one can instead maximize the conditional expected sum recursively on action-observation histories, storing a distribution on masks and the visible queues. The label probes must be chosen on the old side of the possible change. Free inspection of every new mask would give the wrong experiment.

For the physical region $A(r,E)$ define distance by the maximum coordinate difference in the two-way approximation of sets (Hausdorff distance in the maximum norm). Then
$$
 \limsup_{r\to0,\ Er\to\infty}\operatorname{dist}(A(r,E),A_k)
 \le d\left[Np^2+\frac{dp(1+Np)}{1-p}
            +p+\frac{d(1+Np)}{N}+\frac1{spN}\right].                 \tag{1}
$$
The right side is $O_d((1+1/s)/k)$. Here the limsup is along **any** such sequence. In particular $A_k$ converges to the same compact convex set as the physical regions. Indeed by the triangle inequality any two sufficiently advanced regions are close via a fixed $A_k$, and the compact subsets of the bounded square are complete. Equivalently, take convergent subsequences of the distance functions and use (1) to identify their common zero set.

## The clock coupling

For fixed $k$ let $n=\lfloor p/r\rfloor$ and consider a block of $n$ physical epochs. Couple its flag sequence with a trial having probability $p$ of one flag at a uniformly random index, otherwise none. The mismatch probability is at most $r+p^2$. In fact the probability of a unique flag is $nr(1-r)^{n-1}$, uniform in position, and the probability of no flag is at least $1-p$. Match these two common masses. The remaining mass is at most
$$
 p-nr(1-r)^{n-1}\le(p-nr)+nr(n-1)r\le r+p^2.
$$
Use independent couplings in different blocks. On the ideal clock choose a uniform index even when the block has no flag. That index is independent of the flag bit and can be pre-sampled by a controller simulating a physical policy.

## Upper inclusion, compressing any history

Divide traffic into chunks of $N$ blocks, discarding the initial epoch and an incomplete final chunk. The discarded fraction vanishes since $Er\to\infty$. For each chunk the revealed initial mask has the correct stationary law. Sample the physical policy's prior history, seed and entering queues conditionally on that mask. This is a private simulation on finite observations. The entering residents are blocked, and free queries of those labels can install exactly that entering state.

In each round simulate the physical epochs before the uniform index on the old mask using free queries. Those epochs only add failed residents, and at most $d$ distinct bits are needed between consecutive trials. Use the actual counted epoch for the index. Simulate the remaining copies by free queries at the beginning of the next round. The last suffix can be discarded. Although the simulator has a privileged initial observation, it exposes to the simulated policy only its actual queue observations. In particular the position of the trial index never reaches that policy. This is essential for a time-dependent policy.

On a no-flag block the chosen epoch is a uniform sample of the entire copy path, so its expected payment equals the block average. This holds conditional on the entering history and the absence of a flag. With one flag the difference costs at most $d$ per coordinate. Over the chunk add the probability of a clock mismatch. Thus this direction costs at most $d[p+N(r+p^2)]$, apart from the discarded fraction. Mixing chunk laws covers policies that change with traffic history.

## Lower inclusion, playing the experiment with queues alone

Concatenate chunks. At each start use $d$ physical epochs for a scan, one label per epoch. On a constant mask a failed initial resident retries, a working one leaves, and each previously vacant blocked label can be filled. Thus at the end the mask is known and every blocked label is occupied. The virtual game starts empty. The extra physical residents are allowed. Conditional on no change during the scan, the mask has its required marginal law. The scan forgets prior traffic for purposes of the new simulation. The first traffic epoch can be discarded to use the same convention on every chunk.

Each virtual round uses $d$ epochs for its old-mask queries, padding with idles, then $n$ epochs for its trial. A query aimed at a full physical buffer observes its automatic retry. A virtual admission there is recorded internally even when the real send is suppressed. Flags in the scan or query phases cost at most $(N+1)dr$ per chunk in probability, vanishing for fixed $k$. All these unpriced epochs occupy a vanishing fraction of traffic.

For each trial block **replay the same virtual epoch from the same virtual entry history, queues and random tape** on each physical epoch. Retain only the last virtual result. A physical retry can supply the result of a virtual admission. A virtual entering resident absent from the physical queue at a later repeat is treated as live. To check this last inference, each virtual resident was physically present at entry and blocked on the old mask. It cannot have left before the unique change. Once released, its exit must remain working through the rest of this block, provided there is at most one change. A new virtual resident created within a repeat was either just admitted or was already physically present. These facts give the virtual observations by induction within each slot. One can choose any legal fallback on inconsistent observations.

Thus on the coupled clock every final virtual result uses exactly the intended mask. Entering virtual residents remain a subset of real residents after each block. To control costs, also exclude a change in a block where the trial tree on the old mask would admit a new blocked packet. In the ideal game this property is decided before the independent flag, by fixing all past bits and the current random tape. On a no-flag round it adds a resident. The number of rounds with any such addition is bounded in expectation by $d(1+Np)$, since each label can become blocked at most once per stretch, even counting the free queries. More precisely, let $I_j$ indicate that hypothetical admission and $D_j$ the ideal redraw. The probability of any excluded coincidence is at most
$$
 \mathbb E\sum_j I_jD_j=\frac p{1-p}\mathbb E\sum_j I_j(1-D_j)
 \le\frac{dp(1+Np)}{1-p}.
$$

Outside these exclusions the extra physical residents can only come from the initial scan. Indeed on a copy, repetitions of a successful admission leave no occupant and repetitions of an admission to a blocked exit leave exactly the virtual resident. On a change, earlier repeats add no blocked packet and later repeats use the same new mask as the final one. Any surviving extra resident must have been blocked at every change since the scan. Its expected contribution is bounded without conditioning on the good event, by summing the unconditional ideal survival probabilities $(1-sp)^j$ for $0\le j<N$. This costs at most $d/(spN)$ in mean failures.

On no-change rounds without a new blocked admission every repeat reproduces the virtual payments apart from those extra failures. Charge $d$ per coordinate on the other rounds. The expected fraction charged is at most $p+d(1+Np)/N$. Charge the same full range on any exceptional chunk. These bounds give (1) on sending $r$ to zero at fixed $k$. An incomplete terminal chunk has vanishing fraction. Conditioning on the good event is never used to assign a probability to a new exit bit.

## From the limit to a required rate

Write $Y$ for the expected maximum live matching size. No more than $d$ blocked admissions occur per draw. Thus capacity is at most $Y$. To attain it, scan all labels periodically at intervals tending to infinity but $o(1/r)$, and serve a maximum matching on the most recent observed live mask. The fractional scan cost and chance of a change between scans vanish. The expected failures may be large, which is allowed for this capacity argument.

Let $F(y)$ be the least $f$ on the limiting region at rate $y$. It is convex on $[0,Y]$, with $F(0)=0$ by silence. Hence $(2y+F(y))/y$ is nondecreasing for $y>0$. It is continuous from the left at $Y$ by convexity and closedness, and continuous in the interior. At every strict interior floor $\rho$ the finite optimum converges to $2+F(\rho)/\rho$. For the upper bound repair any vanishing delivery shortfall by an initial coin with vanishing weight on a capacity policy. For the converse take a convergent subsequence. At $Y$ allow vanishing shortfall. This argument needs neither independent exit bits within a draw nor a bounded controller memory.

The [clock and packet checks](../../scripts/experiments/multi_limit.py) independently test both uses of a block. A finite experiment optimizes only its own horizon. Formula (1) is an explicit approximation guarantee, and can be conservative.

## Formal checks for one change and the accumulated error

[MultiBlock.lean](../../lean/Sea/MultiBlock.lean) represents each
nonempty trial as a decision tree that branches on the entire queue
report. Write $B$ for the blocked exits, $V$ for virtual residents,
$P$ for physical residents and $A$ for the virtual send set. The
decoder after a slot is
$$
 \widehat V'=(V\cup A)\cap P'.
$$
It uses just the next physical report $P'$ and the virtual record.
Whenever $V\cap B\subseteq P$, theorem `decode` proves that the
decoded report is correct. Theorems `Trial.reports` and
`Trial.lastHistory` propagate correctness along the adaptive path
and to the last replay after a single change. This part works even
when earlier trials added blocked residents.

For the cost argument let $W$ be the final virtual queue of a trial.
On a fixed mask, `Trial.repeatTrial` gives the physical result
$W\cup(P\cap B)$ after **any positive number** of repeats.
When the old trial adds no blocked resident, `Trial.quietCopy` checks
that admissions agree in every slot of that copy. In this case
`Trial.oneChange` gives the same union formula after a change anywhere
in the block, with $P$ still the original queue and $B$ the new mask.
Theorem `Trial.excess` checks that each extra resident was already
extra at entry and remained blocked.

The arithmetic uses integer masses. In units of total mass one, let
$A_0$ be the expected number of no-flag rounds that add a blocked
resident in the trial, $Z$ the expected number of coincidences, and
$J$ the expected number of flags. At a flag split the same indicator
of a hypothetical addition occurs on both sides. For a weighted tree
starting with $v$ residents, `counts` proves
$$
 J=Np,\qquad A_0+Z=Z/p,\qquad A_0+v\le d(1+J).
$$
Theorems `clock` and `clockScale` check the bounds on clock masses.
Theorem `geometric` sums the survival bound, keeping the terminal
mass. Given the union bound on excluded chunks and the payment charges
above, `rare` and `budget` give the following coarser bound on each
coordinate error for a complete chunk in the lower inclusion, with
$k\ge2$ and $n\ge1$.
$$
 d\left[\frac{2+3d+1/s}{k}+Nr+(N+1)dr+
          \frac{(N+1)d}{Nn}\right].
$$
The last term accounts for all $d(N+1)$ unpriced epochs. Constructing
the coupling, simulating prior histories, translating the packet laws
to the weighted trees and charges, and passing to the limit in (1)
are the mathematical arguments above.

## Connected nodes

- Uses [What can one group learn from another group's retries?](../../anchors/multi.md)
- Uses [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Enables [A joint advantage before one mean redraw interval on any matching graph](multi-cross.md)
- Enables [An exact certificate for hidden changes on a matching graph](multi-graph.md)
- Enables [Can a retry on one route save attempts on a different route?](../../causeways/multi.md)
- Enables [When a fifth relay first lowers the price on an asymmetric graph](return-frontier.md)
- Enables [How much can perfect change notifications save on an arbitrary graph?](return-flag.md)
- [Research index](../../INDEX.md)
