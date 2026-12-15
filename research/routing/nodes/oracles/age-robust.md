---
id: "oracle-age-robust"
title: "Which comparisons survive paid signalling, receipts and short runs?"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-age-payoff", "proof-age-mask", "proof-age-series", "proof-age-refresh", "proof-age-many", "proof-age-transfer", "oracle-age-census"]
enables: ["proof-age-receipt", "proof-age-scale", "proof-age-joint", "oracle-age-audit", "proof-tree-fix"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_robust.py", "command": "python scripts/experiments/age_robust.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Which comparisons survive paid signalling, receipts and short runs?

**The ordering can reverse twice.** Two fair parallel routes give a held sender more live opportunities than a queue sender over two epochs, yet fewer actual deliveries. Over three epochs the queue sender still delivers more, until the held sender gets receipts at each epoch end. In the slow-redraw limit those receipts suffice to reach live capacity on either route model. A mandatory occupancy stream can also reverse the price comparison even on one relay.

Use the [dated reports](../proofs/age-structure.md) and [forward sweeps](../proofs/age-series.md) with free changes, saturated offers, $E$ epochs of $b\ge2$ slots, stationary bits, initially empty unit buffers, automatic retries and successful final drain. A held command repeats in every slot of its epoch. A queue controller has pre-slot occupancies and past commands, without reports or receipts. Change one feature at a time. Fees below count attempts and consume no transmission time. A receipt identifies the route and slot of a successful exit, including service of an old resident. The held sender receives the vector for the whole epoch only after committing all its choices for that epoch.

## What stays exact at fixed redraw probability

For a [finite payoff table](../proofs/age-payoff.md) write $g_A(x)\in[0,M]$ for opportunities per slot on mask $x$. Let $H(a)$ be the optimum with reports alone of integer ages $a$, $Y=\mathbb E\max_A g_A(X)$, $C=\{i\mid a_i=0\}$ and

$$
 V_C=\mathbb E\max_A\mathbb E[g_A(X)\mid X_C].
$$

Use the common clock of redraw probability $r>0$. For **opportunities**, at every horizon,

$$
 V_C\le H(a)\le H_{\rm ack}(a)\le H(\min(a,1))
 \le Y-r(Y-V_C).                                             \tag{1}
$$

The minimum acts coordinate by coordinate. Grant the entire strict past of the masks. It determines all earlier service together with the commands. By the Markov property only the last mask and the current bits on $C$ matter now. The reports with delays truncated to one give just this information, including the previous reports on $C$. Their choices do not influence the future observations. Granting the current redraw flag as well gives $Y$ on copies and $V_C$ on redraws. Ignoring information proves the other inequalities. The proof allows any receipts determined by past service. At ages zero or one receipts add exactly zero opportunities. The last inequality can be strict. At $r=1/2$ the fair conflict star with all ages one has $33/32<17/16$ because copying and redrawing can favor different actions.

Thus the common optimal action criterion still decides equality to $Y$ with receipts at fixed $r$. On full support this includes the [rank differences](age-census.md), the matroid circuit test and the [parallel-branch test](../proofs/age-series.md) for the corresponding one-path scores. Use actual zero delays for $C$. The [conflict star](../friction/age-circuit.md) still loses with a current centre and both leaves delayed. With fair bits its opportunity loss with receipts is at least $r/8$ and at most $[1-(1-r)^{\min(a_1,a_2)}]/8$. On separate link clocks a simultaneous redraw of all delayed bits gives the same zero-loss test under independent bits, replacing the factor $r$ in the last bound of (1) by $r^{|C^c|}$ when delays are present.

Reports alone still give the history filter, the matroid greedy order and weighted sum, the star formula and the path posteriors with their finite probabilities, including $(1-r)^{a_i}$ for each survival. The census is a static calculation and stays unchanged. Receipts can change the posterior and give actions informational value. The report-only formulas can then underestimate opportunities even for a matroid. For queues alone, the first slot of every fresh stretch is blind, including startup. Thus

$$
 Q_{\rm opp}\le Y-\frac{1+(E-1)r}{bE}(Y-V_\varnothing).
$$

For the rank-one pair below this is exact at $E=b=2$.

**Delivery error.** Suppose on every constant stretch the absolute discrepancy between admissions and summed opportunities is at most $D$, uniformly over controls. Use $D=d$ for $d$ two-hop relays and the total number of route buffers for committed paths. With probability at most $h$ of any redraw per boundary, the two optima for any one information pattern differ by at most

$$
 \varepsilon=\frac{D[1+(E-1)h]}{bE}.
$$

Indeed this holds for each policy separately by counting stretches. Take $h=r$ on the common clock. A strict opportunity ordering by more than $2\varepsilon$ therefore survives for deliveries. For a single path always sending stays optimal, including with receipts. At fixed $r$ its limiting delivery correction can persist, for example $r/(12b)$ for a fair two-link route. For shared buffers allowing rerouting the bound needs a separate argument. The [cycle formula](../proofs/age-series.md) describes a slow-redraw limit.

## What receipts recover as redraws become rare

Here is a sufficient condition for **any finite menu**, even without singleton probes. Keep finitely many masks. Suppose each action can be repeated for $n$ whole epochs, with the observed total on a frozen mask differing from $nb\,g_A(x)$ by at most $B$ from every starting state. This holds for tracked admissions with $B=D$. For receipts of exits use $B=D+$ the maximum inventory, by conservation. It holds trivially for exact observable rewards.

Let $\delta$ be the smallest strictly positive difference between scores at one mask, minimized over masks admitting a difference. Choose $n$ with $2B<nb\delta$. If all actions tie everywhere, skip testing. Otherwise spend $K=n|\mathcal A|$ epochs testing, then repeat an observed maximizer until the next block of $L\ge K$ epochs. No redraw inside a block implies that the observed maximizer is optimal on its mask. Truncating the last block, the achieved delivery rate $y$ satisfies

$$
 Y-y\le\varepsilon+M\big[K(1/L+1/E)+(L-1)h\big].              \tag{2}
$$

At most $K\lceil E/L\rceil$ epochs test. Each block has probability at most $(L-1)h$ of an internal redraw, so charge its full length in that case. The same calculation applies to a queue scan revealing a maximizing action in $K$ epochs, in particular to the reliable-entrance menus. For those menus the right side of (2) plus $\varepsilon$ being less than $Y-H(a)$ certifies a finite queue delivery win against reports alone.

With $r\to0$, $Er\to\infty$, fixed graph and $h=O(r)$, take $L$ of order $r^{-1/2}$. The uniform upper bound $Y+\varepsilon$ and (2) give held capacity **$Y$ at every report age with receipts**. The earlier positive-loss and positive-refresh conclusions for report-only throughput disappear. A fair pair of routes with random entrances has $Y=7/16$ against occupancy alone at $25/72$, so granting held receipts even reverses the queue advantage for survival below $14/27$. Information about successful **admissions** suffices here too. A charge per receipt collected only during tests vanishes at fixed graph.

The same probing argument works for a finite menu of repeatable command words, such as the simple cycles in the shared-buffer calculation. Suppose each complete repetition count has total error bounded by $B$ relative to its word mean times the number of slots, uniformly from every initial state. Test each word long enough that its measured mean has error below $\delta/2$, using $K$ test epochs in total. On a good block exploit in complete words. For maximum word length $P$ in epochs, replace the right side of (2) by

$$
 M\big[(K+P-1)(1/L+1/E)+(L-1)h\big]+(B/b)(1/L+1/E).
$$

The last incomplete word loses at most $P-1$ epochs. The bounded initial-state error is paid once per exploitation interval. For the shared vertex model, monotonicity and conservation bound this error by the number of internal buffers by comparison with a periodic initial state. The live rate is at most one when a path works and a frozen broken cut admits only a bounded transient of deliveries otherwise. Hence the same limiting conclusion holds there. No assertion about prices follows just from throughput probing.

## How much occupancy signalling costs

First charge $\kappa\ge0$ attempts **every traffic slot**, even when idle, for the entire queue vector. For a per-bit tariff multiply by the vector length. Throughputs, posterior tests and throughput refresh gains are unchanged. At fixed delivery rate $y>0$ the price increases by exactly $\kappa/y$. A score charging attempts with coefficient one falls by $\kappa$. At floor $\rho$ the optimizer can change rate. If $P_\kappa$ denotes optimal queue price and $Y_Q$ queue capacity, then

$$
 P_0(\rho)+\kappa/Y_Q\le P_\kappa(\rho)\le P_0(\rho)+\kappa/\rho .
$$

Use the finite capacity at finite horizon. In the [mask comparison](../proofs/age-mask.md), the upper policy serves at $Y$, so its bound becomes $(\bar f+\kappa)/Y$. At capacity the exact symmetric quota premium gains $\kappa/Y$. The obstructions to a universal inverse-rate premium remain.

* **A surviving joint win.** The [mixed-age eight-relay example](../proofs/multi-mixed.md) at floor $3/2$ gives rate $5/2>2381/1024$ at charged price $286/93+2\kappa/5$. This beats even the held lower price bound $5443/1536$ when $\kappa<111505/95232$. Conversely every queue costs at least $3+\kappa/(221/64)$ by the [independent-exit bound](../proofs/matching-queue.md). For $\kappa>221/64$ this exceeds four, attained by a held fixed basis at rate two. These are sufficient thresholds.
* **A sharp reversal.** One reliable entrance and one fair exit, $b=2$, $E=1$. Both attain $3/4$ deliveries per slot. To attain it the held sender must transmit twice. A queue sender can skip the second attempt when full. Expected data attempts are $9/2$ and $4$, respectively, for $3/2$ deliveries. Capacity prices $3$ and $8/3+4\kappa/3$ cross at $\kappa=1/4$.
* **A limiting reversal.** On the same relay with infinitely old scaled reports, let the held fraction of attempts be $u$. The chance of no redraw since the latest report vanishes, so the limiting rate is $u/2$. Dead selections cost at least $u/2$ failed exits and $u/2$ rejected entries per slot up to vanishing errors. Always transmitting gives price four. A queue sender pays at least three before signalling and attains it at rate $1/2$ by sending whenever empty. Thus at every positive floor through $1/2$ the two optimal prices are $4$ and $3+2\kappa$, crossing at $\kappa=1/2$.

### When only requested observations cost money

Charging $\kappa$ only when the vector is requested is a different contract. The reliable-entrance tests in (2) need at most $bK$ polls per block. Two further results survive sparse observation.

**Two random entrances.** In the [two-route calculation](../proofs/age-series.md), test the two routes in consecutive slots at each block start. Take a single pre-slot observation just after both tests. Retain the priority of the most recently observed full-to-empty transitions among empty relays, updating it at scans. Use the selected route until the next scan. This costs at most $\kappa(1/L+1/E)/b$ per slot.

On a frozen stretch each relay's first test sets its post-test occupancy permanently, including under later silence. Since $b\ge2$ both probes see one mask. If the preceding stretch had a scan, its last vector is therefore the true starting occupancy of this stretch. The first new sample identifies exactly which previously full relays drained. That priority is optimal in the conditional experiment of the two-route proof. Later scans on the same stretch preserve the order. Waiting for scans and testing cost $O(Lr+L/E+1/L)$ in rate. A completed stretch without a scan has length at most $L$ epochs. The expected number of such stretches is at most $(1+Er)Lr$. Each successor has conditional expected length at most $1/r$, so the fraction charged for these successors and startup is $O(Lr+L/E+1/(Er))$. The same coupling to the always-tested occupancies applies, since a completed scan still forces both tests. Thus the fair rate $25/72$ survives.

**Two-hop prices.** For the maximal-service policy of the [mask comparison](../proofs/age-mask.md), sample at intervals of $L$ epochs. From a resident set $F$ repeat the prescribed maximum set $A$ outside $F$ blindly until the next sample. On a constant mask $X$ the first sweep gives $F'=(F\cup A)\setminus X$, unchanged by repetition. The tie rule and observations therefore produce exactly the old iteration at sample times. A redraw inside a settled interval has the same effect at its next sample, since the preceding sweeps kept $F$ unchanged. Rejections in unsettled intervals are allowed and cost attempts.

From any interrupted interval, a frozen mask settles after at most $d+2$ more intervals since each nonterminal full interval adds a resident after the first. The expected fraction of transient slots is $O_d(Lr+L/E)$. For the invariant calculation project each epoch to the pair reached if its mask stayed fixed. Copies leave the projection unchanged. At a redraw after settlement it has precisely the old transition kernel. The next flag is independent of an unsettled past, so the average balance error is $O_d(Lr+L/E+1/(Er))$ after dividing by $Er$. Outside transients the delivery and failure counts are the old settled counts. Both rejections and signalling now vanish per slot. This preserves the limiting two-hop upper bound and, by the free-observation converse, the exact symmetric quota capacity price. With several internal buffers blind repetition can trap additional residents, so this price argument is limited to one relay per route.

## Exact finite experiments

Take fair independent bits on each common draw, $r=1/2$ and $b=2$. The table uses two traffic epochs. The pair allows one reliable first hop to either of two relays. The star allows its centre or both leaves. The parallel example has two disjoint two-link paths with both links random, one route per slot. Zero means an actual current observation. Queue and live controllers can change every slot. Live sees the current mask and queues. In each cell the first number is optimal opportunities per slot and the second is optimal deliveries per slot, **optimized separately**.

| Menu and ages | Reports | Reports and exit receipts | Queue | Live |
|---|---|---|---|---|
| Pair $(0,1)$ | $3/4,\ 111/128$ | $3/4,\ 111/128$ | $21/32,\ 57/64$ | $3/4,\ 115/128$ |
| Pair $(1,1)$ | $5/8,\ 13/16$ | $5/8,\ 13/16$ | $21/32,\ 57/64$ | $3/4,\ 115/128$ |
| Pair $(1,2)$ | $5/8,\ 205/256$ | $5/8,\ 13/16$ | $21/32,\ 57/64$ | $3/4,\ 115/128$ |
| Pair $(2,2)$ | $9/16,\ 97/128$ | $19/32,\ 51/64$ | $21/32,\ 57/64$ | $3/4,\ 115/128$ |
| Star $(0,2,2)$ | $33/32,\ 5243/4096$ | $2141/2048,\ 10775/8192$ | $137/128,\ 359/256$ | $9/8,\ 719/512$ |
| Parallel $(2,2,2,2)$ | $19/64,\ 1685/4096$ | $41/128,\ 7/16$ | $149/512,\ 453/1024$ | $7/16,\ 1151/2048$ |

For the first pair, even the best delivery tie-break among opportunity-optimal held policies achieves only $53/64$. In the next two rows increasing the older age costs zero opportunities yet strictly reduces optimal report-only deliveries. The last row reverses the ordering of reports and queues when passing from opportunities to deliveries. Terminal residents contribute to delivery counts and the queue can redirect its second offer.

Keep the parallel example and increase only $E$ to three. For deliveries, reports alone give $78061/196608$, queues give $6939/16384$, and adding exit receipts to reports gives $2647/6144$, in increasing order. Admission receipts in place of exits give $5267/12288$. For a single random two-link path at $E=4$ all five controllers attain $2475/8192$.

### Reproduction

Run the [finite experiment](../../scripts/experiments/age_robust.py) with Python 3. It prints exact JSON including prices at maximum delivery rate.

~~~sh
python scripts/experiments/age_robust.py
~~~

The dynamic program groups hidden mask and occupancy histories by the next observation. For a held decision step it repeats one action for $b$ sweeps before branching, otherwise it branches after one sweep. Initial monitoring starts at the oldest report date, a fully observed mask screening off earlier history. Keep the current mask and any past bits still awaiting reports. On a sweep let $q$ be the occupied set and $U,V$ the live entry and exit sets. New admissions are $N=(A\cap U)\setminus q$, exits are $(q\cup N)\cap V$ and $q'=(q\cup N)\setminus V$. Charge $|A|+|q\cup N|+|q'|-|q|$ so the last two terms telescope to the drain.

For each action sum immediate rewards and continuation maxima over its observation classes before maximizing. One lexicographic pair maximizes opportunities then admissions. A second maximizes admissions then negative attempts. All weights are integers after clearing transition denominators. Independent enumeration of 256 four-date mask paths checks the $(1,2)$ pair with and without exit receipts. The code also checks 192 frozen continuations for the two-probe sample. The limits and sparse-observation arguments above are written proofs.

## Connected nodes

- Uses [An age–capacity theorem for scheduled networks with finite storage](../proofs/age-payoff.md)
- Uses [What a live mask saves over queues](../proofs/age-mask.md)
- Uses [When do link ages combine along a route?](../proofs/age-series.md)
- Uses [Which reports should be refreshed?](../proofs/age-refresh.md)
- Uses [How much can queues reveal on many parallel routes?](../proofs/age-many.md)
- Uses [How much does a wrong live probability cost?](../proofs/age-transfer.md)
- Uses [When can one choice serve every completion?](age-census.md)
- Enables [Delayed departure counts cap the effective age of every report](../proofs/age-receipt.md)
- Enables [Growing the route pool changes the delay threshold and the cost of using it](../proofs/age-scale.md)
- Enables [One queue policy beats both held optima below a mean redraw interval](../proofs/age-joint.md)
- Enables [What was checked in the age and feedback cycle](age-audit.md)
- Enables [Which delays cost deliveries through finite buffers?](../proofs/tree-fix.md)
- [Research index](../../INDEX.md)
