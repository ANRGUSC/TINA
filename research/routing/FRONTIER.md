# Next research questions

[Overview](README.md) · [Index](INDEX.md) · [Reusable results](HOOKS.md) · [Checkpoint](.rising-sea/state.json) · [Earlier queues](#archived-priorities)

## Standing targets · read before ranking

**[TARGETS.md](TARGETS.md) was revised on 2026-12-16 after cycle ten.** Target 1 is an
age–capacity theorem for general networks, now with rungs for fixed
redraw rate, sharp rates and complexity. Target 2 is the worth of queue
feedback, with its first stage corrected. **Target 3 is new**: a tree
controller with immediate local acknowledgements, a windowed link
estimate and broadcast route costs. The remote controller of the
earlier cycles stays in scope.

The three highest priorities must name their target and rung. All target
statements are questions pending proof or refutation. Earlier questions
on price-program exactness remain parked with their scores and tests.

## Cycle twelve · Which deliveries can a sender observe?

Start with **ECHO**. A lost acknowledgement (ACK) can leave a packet at the receiver and a copy at the sender. Counting only replies would miss both the first delivery and the cost of duplicates. Run **CAP** alongside it for the [primary target](TARGETS.md). **POWER** uses ECHO's packet accounting for a long comparison of the tree controller and the local queue sender.

| Rank | ID | Target | Rung | Score | Track | Budget | Question |
|---:|:---:|:---:|:---|:---|:---|---:|:---|
| 1 | ECHO | 3 | 1–2 | 5+5+5−1 = 14 | S1 | 3 | How many distinct packets reach the sink when a lost ACK can trigger a duplicate? What can the sender infer? |
| 2 | CAP | 1 | 4–5 | 5+5+5−2 = 13 | SD | 2 | With capped retries, when does one departure count recover the rate and price of labelled reports? |
| 3 | POWER | 3 | 5–6 | 5+5+4−1 = 13 | SD | 2 | Over hours of traffic, where does either sender win on delivery and energy per distinct packet, with both able to resume service? |
| 4 | TRACE | 3 | 2 | 5+5+4−1 = 13 | S1 | 3 | Can the source bound the tree controller's loss from the ACKs and advertisements it actually hears? |
| 5 | PATH | 1 | 3–4, 7 | 5+4+4−1 = 12 | S1 | 3 | At fixed redraw probability, how close can selected path receipts come to both path histories? |
| 6 | ALARM | 3 | 3 | 5+4+4−1 = 12 | S1 | 3 | How soon can a source detect a failing relay exit if only the relay hears its ACKs? |
| 7 | NOISE | 1 | 4, 7 | 5+5+3−1 = 12 | S1 | 3 | What is the sharp cost of learning from noisy selected outcomes at the same delay as full reports? |
| 8 | FILL | 1, 2 | 3–5 and 2a | 5+4+4−1 = 12 | S1 | 3 | What remains of the many-route rate and price bounds when a disappearing packet might have exhausted its retries? |
| 9 | SHARE | 2 | 2a | 4+4+4−1 = 11 | S1 | 3 | Can the price of observing only queues be bounded independently of how many routes share a relay? |
| 10 | WAVE | 3 | 4 | 4+3+5−1 = 11 | SD | 2 | With repeated changes, when do timer resets delay a useful switch or prolong a loop? |
| 11 | LOSS | 1 | 8 | 4+4+4−1 = 11 | S1 | 3 | Can the loss from stale reports itself be approximated to relative error on graphs of bounded treewidth? |
| 12 | FIT | 2 | 2b | 4+3+4−1 = 10 | SD | 2 | Can a queue sender learn a low-cost mixture and meet its rate floor without knowing the redraw law? |
| 13 | SCALE | 1 | 3–4 | 4+3+4−1 = 10 | S1 | 3 | How does throughput of the remote controller change when storage grows with the mean redraw interval? |
| 14 | SET | 1 | 3, 6 | 3+3+4−1 = 9 | SD | 2 | Can a fixed refresh budget be allocated efficiently across series and parallel branches? |

Scores add unification, blocker removal and falsifiability, then subtract redundancy. Each component runs from 1 to 5. **The cutoff is 11 of 14.** Budgets count revisions to a structural argument (S1) or a direct calculation (SD). CAP uses familiar finite control methods but can expose the first failure of an aggregate receipt exactly. POWER tests whether the ranking survives both a change of units and recovery from silence. TRACE then asks which performance claims a source can check locally. FIT, SCALE and SET retain their earlier tests below the cutoff.

### Decisive tests

Use the [local radio](nodes/sea/tree-model.md) for Target 3. Unless varied, each node hears only its own selected link's immediate ACK. The source learns relay costs or backlogs only from paid, delayed, lossy advertisements. Keep finite buffers, per-hop retry caps and independent link clocks at fixed redraw probabilities. For the remote and occupancy experiments specify the different feedback explicitly.

1. **ECHO · Separate data reception from ACK reception.** Extend the [packet simulator](scripts/experiments/tree_sim.py). Give each decoded frame a separate chance of returning its ACK, even on overflow or a duplicate. An arriving ACK retires the sender's copy. Otherwise retry up to the cap. Cache packet IDs after admission, suppress repeats and count each ID once at the sink, including after a parent change. Reconcile distinct offers, first deliveries, IDs still pending and losses separately from copy drops. Recover the [anchors](anchors/tree.md) with perfect replies. For independent trials on one edge with data and reply probabilities $f,h$, check $1-(1-f)^R$ for delivery and $1-(1-fh)^R$ for acknowledgement. On two direct routes assign $(f,h)=(.9,.5)$ and $(.5,.9)$ in random order at each hidden common redraw. For $R=1,3$ test whether any adaptive choice can distinguish the two states from ACKs alone. Quantify the gain from age-one state reports and compare with a paid receipt carrying the last decoded ID. Repeat on the diamond. Check the [protocol sources](nodes/oracles/tree-literature.md) before interpreting any cache or ACK convention as deployed behaviour.

2. **CAP · Find the first ambiguous expiry.** On the [buffered star](nodes/proofs/tree-fix.md) use $b=2,r=1/2$ on each clock model. Keep the current centre and age-two leaf reports. Compare no receipts with two forms of feedback delayed one epoch. One gives the total departures and the other identifies departures by slot and relay. Benchmark against age-one leaf reports. No other ACKs or queue reads. Set $R=1,2,3,4$ exit attempts per resident, discard at exhaustion and count actual departures without a drain. Track remaining attempts through the last fully reported mask. Test for a common optimal age-one action across compatible states, checking gain from empty and price ties in every reachable recurrent class. Certify equality or a strict gap with rational Bellman inequalities. Retest with a public coin that enables all new offers with probability $1/2$ per slot and compare minimum attempts at a common feasible floor.

3. **POWER · Charge the whole radio.** Reproduce the [burst roots](nodes/proofs/tree-cross.md) and [paired sweep](nodes/oracles/tree-sweep.md) in their original units. Use at least 12 fresh paired seeds per setting on four-hour runs at 32 frames/s without clearing inventory or counters. Start with mean redraw intervals 1 s and 60 s, loads 0.25 and 1 packet/s and the earlier stress load of .95 per frame. Keep $K=16,R=30,W=5$. Match periods at eight frames before varying the tree timer and sweeping $W$ and the beacon period near sign changes. Compare the tree with two queue rules. One uses the fixed failure sample. The other uses the [forced service repair](nodes/proofs/tree-silence.md). Keep the original queue rule as a control. Vary reply loss and [link contrast](nodes/friction/tree-cross.md) separately.

   Record time transmitting, receiving, listening and asleep at every node, including control, lost replies, timeouts and probes. Charge listening even on silent turns under the declared wake schedule. Check a sourced radio power table or report break-even power ratios. Keep attempts per delivery alongside energy per distinct delivery. Pool totals before division. Report the fraction of offers delivered within 10 s, survivor delay, drops, duplicates, final stock, [runs with zero deliveries](nodes/oracles/tree-oracle.md) and certified stops. Use uncertainty intervals over independent paired seeds, screening and confirming sign changes on separate seeds. For a small finite version, solve for recurrent rewards without the seven-frame restart and compare its signs with the long simulation.

4. **TRACE · Bound the cost of a decision from its transcript.** Start from the [two-hop ACK bound](nodes/proofs/tree-lag.md) at $K=R=1,P=3,D_c=1$. Make reverse reception depend on the entrance state. Filter hidden link states and relay estimator windows using selected ACKs, received messages and missed scheduled broadcasts. First reproduce the constant-reception bound. Then compare cumulative conditional deliveries with the age-$(1,D_c+1)$ report optimum. Seek upper and lower errors computable from the local transcript and known law, with a certified truncation error. Test both sides of the direct contrast threshold and the [failed lower bound](nodes/friction/tree-lag.md). At $R=2$ exhibit histories with the same last reports but different hidden inventories, or give a sufficient update that survives retries.

5. **PATH · Bound the optimum at a fixed lag.** On the [two unbuffered paths](nodes/proofs/tree-ack.md) take $r=1/2,\ell=2$, one attempt per epoch, drops on failure and only the selected delayed success bit. Reproduce the [eight-epoch check](nodes/oracles/tree-remote.md). Track each path's posterior on zero, one or two working links and the commands whose receipts are pending. Bound the infinite-horizon value to within $10^{-3}$ per epoch using a feasible policy and an upper bound allowing all compatible beliefs at a history cutoff. Test whether following the latest reported success is optimal. Separate the remaining loss to both histories from their loss to full links.

6. **ALARM · Move the detector upstream.** Give the relay an exit changing from $3/4$ to $1/4$, with a known $1/2$ alternative at the source. Use the [deadline comparison](nodes/proofs/tree-detect.md) with geometric hazard $1/8$ per frame and false-switch probability at most $1/10$. First hold the same forwarding schedule up to the alarm, with $K=4,R=3$ and one source offer per frame. Give the source its entrance ACKs and a cost or backlog every fourth frame subject to loss and delay one. Compare with granting the relay's actual ACKs. For each observation stream minimize expected post-change frames before the alarm over randomized stopping rules, censoring at frame 10. Score both elapsed frames and failed exit attempts, including cap drops and missed observations on idle turns. Then let each sender choose when to wait and recalibrate the tree and backlog rules to the same false probability. Check the [physical backlog](nodes/friction/tree-detect.md) separately. In the direct minimax test resolve a good-link mean run of 12, between the proved levels 4 and 20.

7. **NOISE · Distinguish exploration from decoding.** Replace the [safe and variable commands](nodes/proofs/tree-rate.md) by one lossy attempt each. One succeeds with probability $1/2$, the other with $1/4$ or $3/4$ on a hidden fair redraw clock. Drop failures. Compare selected outcomes, both potential outcomes and the true probability state, all through the same cutoff $t-a$, with no other reports. Take the long run first at each $r$, then test $\sqrt r$ against $\sqrt{r\log(1/r)}$ loss at fixed $a$. Bound the cost of abandoning a probe after bad evidence against the time to notice recovery. Add older state reports and test their marginal gain against the [failure of age clipping](nodes/friction/tree-rate.md).

8. **FILL · Distinguish discharge from discard.** Keep the [independent-clock routes](nodes/proofs/tree-clk.md), with pre-slot occupancies alone and no ACKs. Count actual deliveries. Start with $b=2,u=v=1/2$. Take the horizon to infinity before varying $r,d$ and the exit cap $R$. At $R=1$ every post-slot store is empty. At larger caps test certificates requiring a discharge strictly before expiry. Find the smallest growth of $R$ that recovers the $d^{-1/2}+r^{1/3}$ rate gap and measure price near capacity, including the three paid readings. Give entrance ACKs as a separate comparison. In the unlimited case test whether adaptive timing improves the leading coefficient of the scan bound.

9. **SHARE · Remove private storage.** In the [known-law price comparison](nodes/proofs/age-mask.md) send at most one packet per slot through a reliable entrance to one of $d$ unit relays. Their independent middle links feed a single unit relay with a common final exit. Sweep in fixed order with compulsory retries, charging attempts at a full receiver. On common redraws draw the middle links and final exit independently and fairly. Compare free occupancy observations alone with the same observations plus the current mask. Neither gets extra receipts. In the slow-redraw traffic limit test equality of capacities first. At every common positive floor bound the premium uniformly in $d$ or construct a growing lower bound. Track how often several old residents compete for the single place.

10. **WAVE · Let two changes overlap.** Start with the [three-hop timing and loop tests](nodes/proofs/tree-depth.md). Let the origin's estimate update again from actual selected ACKs before the first change arrives. Tag versions for scoring only. On the same loss tapes compare fixed timers, cancellation on reset and retaining the earlier pending send. Measure the chance the fork acts on a still-current change, time on an obsolete branch, beacons, loop drops and missed deliveries. Include a return to the old cost before receipt. Check whether excluding a neighbour that points back prevents count-up on two nodes and on three.

11. **LOSS · Estimate a rare disagreement.** Use [unbuffered interference](nodes/direct/tree-hard.md) with independent clocks, rational live probabilities, delayed reports alone and one attempt per scheduled link. Detect zero loss by components first. For positive loss, keep a joint table for live optimum and realized service of the report-optimal action on a supplied bounded-width decomposition. Test relative approximation of $Y-H$ on paths with just the endpoints stale and on diameter-four trees. Force the disagreement probability to be exponentially small. Bound bit complexity and relative error on the loss directly, or give a hardness reduction. With support restrictions, test which four-completion witnesses remain available.

### Tests retained below the cutoff

For FIT and SCALE use a stationary common redraw clock, saturated sources, free changes, $b\ge2$ slots per epoch, $r\to0$ and $Er\to\infty$ over $E$ epochs. In both experiments the queue sender sees pre-slot occupancies only. Keep compulsory retries and terminal recovery. SET is a single draw.

12. **FIT · Learn the rate before choosing the mixture.** Use reliable entrances, two hops, a matroid menu, known horizon and unknown full-support joint exit law and $r$. During a pilot rotate singleton tests, using retries at full relays. Let $N_n$ count observed changes on one regularly tested relay by epoch $n$. Try stopping at $n(1+N_n)\ge E$. Prove or refute both $n/E\to0$ and $nr\to\infty$ in probability. Estimate the law from complete scans and target the lower boundary in rate and failures of silence, fixed feasible sets and the [maximum-service policy](nodes/proofs/age-mask.md). Require vanishing floor shortfall and vanishing price excess over that known-law mixture at every fixed feasible floor, including capacity. Repeat the [misspecification tests](nodes/proofs/age-transfer.md) and count both misses and excess attempts.

13. **SCALE · Resolve intermediate growth.** Keep [parallel routes on a common clock](nodes/proofs/age-scale.md), with independent bits on each draw, equal scaled age $0<\alpha<\infty$, no receipts and one held route for all $b$ slots of an epoch. Let $d\to\infty$ jointly with $r\to0$, $dr\to\lambda\in(0,\infty)$ and $Er\to\infty$. Put $z=e^{-\alpha}$. Between $z+(1-z)uv$ and $z+(1-z)[uv+u(1-v)/b]$, compute the held limit and its crossing with queue rate $u$. Focus first on $\lambda uv<\alpha$. Track the time since each reported-live route was last used. Test whether selecting the least recently used of them maximizes admissions, or whether switching to a fresh relay with a failed report recovers enough storage to compensate. For fair links, $b=2$ and $\alpha=1$, check $\lambda=1,2,4$ against both endpoint bounds.

14. **SET · Preserve the distribution of route quality.** Use one [committed path](nodes/proofs/age-series.md), independent fair edges, one draw and $k$ current reports chosen before observations. Other reports are uninformative. For each subtree and budget retain distributions of the best conditional path success. Combine independent children by product in series and maximum in parallel. Test whether discarding all but the highest mean loses value on small binary expressions. Then seek an additive $\varepsilon$ guarantee for [incremental service](nodes/proofs/age-refresh.md) in polynomial time for fixed $\varepsilon$. Try truncating powers of two below $\varepsilon/2$ and rounding probabilities with a total error budget across merges. Check against exhaustive subsets, including the two-path failure of diminishing returns.

## What cycle eleven resolved

Cycle eleven started at the [owner's specification](TARGETS.md) in `195a6f1`. It scored all seven intake questions alongside the previous six. TREE and LAG took two of the top three places, with FIX between them. All ten tests at or above the cutoff ran. The [audit](nodes/oracles/tree-audit.md) separates written arguments, finite calculations, simulations and kernel checks. All older work remains available in the [index](INDEX.md).

### Tree controller and local queue sender

**An immediate ACK need not lead to an immediate decision.** A tree controller can hear a failure, wait for enough attempts to update an estimate, and still prefer the same parent. A queue sender can stop attempting the very link whose estimate it needs to repair. Both effects are visible with the same lossy radio. Neither requires a remote controller.

| Test | Target | Rung | Finding |
|---|---|---|---|
| TREE | 3 | 1 | The [source comparison](nodes/oracles/tree-literature.md) distinguishes paper illustrations from pinned implementation constants. The [radio](nodes/sea/tree-model.md) charges both senders for neighbour information. [Five examples](anchors/tree.md) recover the original six failures versus one and demonstrate both winners. |
| LAG | 3 | 2 | [Refuted](nodes/friction/tree-lag.md). No report age gives the proposed universal lower bound. The [replacement](nodes/proofs/tree-lag.md) separates the value of a selected ACK from the loss due to the rule using it, with an exact symmetric calculation and a restricted two-hop bound. |
| DETECT | 3 | 3 | At a 3/4 to 1/4 drop with mean good-link run 20 the [minimax cost](nodes/proofs/tree-detect.md) is 7/3 failures. A calibrated virtual queue attains it. [Physical backlog alone](nodes/friction/tree-detect.md) can be arbitrarily worse. The first-switch problem and the finite Bayesian frontier have different optimizers. |
| DEPTH | 3 | 4 | [The timing law](nodes/proofs/tree-depth.md) includes jitter, loss, transport and resets. At three hops one reset policy reduces the mean from 79.48 to 43.56 frames. The eight-offer loop example loses 3.34 expected deliveries. |
| CROSS | 3 | 5–6 | [Two roots](nodes/proofs/tree-cross.md) at redraw probabilities near 0.324 and 0.590 separate the price and delivery crossings in one burst. [Same means and autocorrelations](nodes/friction/tree-cross.md) can give different winners. Both roots disappear when only the amplitude changes. |

The [longer paired trials](nodes/oracles/tree-sweep.md) locate the one-second and one-minute regimes for the stated experimental frame length. At one second the local queue sender with cleared failure windows wins both metrics over 16 minutes. At one minute the tree has lower price and the queue higher rate. Keeping failure counts instead makes the tree win both at both times. The [shutdown theorem](nodes/proofs/tree-silence.md) proves why indefinite service can fail with a finite buffer, retained counts and no independent refresh. The [second implementation](nodes/oracles/tree-oracle.md) also finds a failure at the boundary of the sufficient buffer condition. These are protocol-inspired comparisons, with no claim to reproduce deployed performance.

### Remote controller and occupancy-only comparisons

| Test | Target | Rung | Finding |
|---|---|---|---|
| FIX | 1 | 4–5 | On the [finite pair](nodes/proofs/tree-fix.md), matching live opportunities still loses deliveries. On the star one total departure count per epoch recovers the one-epoch leaf-report optimum on both clocks at $r=1/2$. |
| ACK | 1 | 3–4, 7 | For [two fair two-link paths](nodes/proofs/tree-ack.md), optimal scaled throughput from delayed selected receipts is $1/4+(9Z+3Z^2)/64$, $Z=e^{-\delta}$. The residual loss against both path histories is of order $\sqrt r+1/(Er)$ at interior scaled lag. Current path outcomes still conceal which component failed. |
| CLK | 1, 2 | 3–5 and 2a | Under [independent clocks](nodes/proofs/tree-clk.md) the occupancy-only gap is $\Theta(d^{-1/2}+r^{1/3})$ for $Er\ge1$, also with three paid readings per probe. The price premium over current masks near one is $\Theta(\varepsilon^{-2})$ in the stated traffic limit. These results require unlimited automatic exit retries. |
| RATE | 1 | 7 | The [binary worst case](nodes/proofs/tree-rate.md) at fixed delay and fixed $d\ge3$ costs order $r$. Learning whether to choose a safe single delivery or a risky double costs order $\sqrt r$. Combining dated reports and receipts [refutes a fixed identification delay](nodes/friction/tree-rate.md). |
| HARD | 1 | 8 | For unbuffered [conflict graphs](nodes/direct/tree-hard.md) with full support, delay is free exactly when every component has at most one stale vertex. The test is linear. Exact valuation is #P-hard even on bipartite graphs. The counting and approximation arguments remain written. |

The [independent remote checks](nodes/oracles/tree-remote.md) replay the histories and include witnesses against simplifying the occupancy coupling. The graph loss test concerns scheduled hits. It does not decide long-run deliveries through arbitrary buffers.

**Budget record.** LAG spent one revision replacing the universal comparison by a conditional decision bound. CROSS spent one replacing a single timing threshold by separate metric signs and a contrast test. DETECT moved from direct enumeration to the planned structural proof. No other branch used a revision. The [checkpoint](.rising-sea/state.json) records all ten and the next queue.

**For the owner.** Consider revising Target 3's completion language to ask for observation-specific bounds, a calibrated detector and a rate–price map conditional on contrast and continued sampling. The universal age sandwich, constant-factor backlog detector and timing-only ranking failed. For Target 1, allow the value of combining receipts with older reports to exceed that of either alone. `TARGETS.md` is unchanged.

## Archived priorities

<details>
<summary>Cycle eleven intake, completed ranking and earlier cycles</summary>

## Cycle eleven · G0 intake after the owner update

| Rank | ID | Target | Rung | Score | Track | Budget | Question |
|---:|:---:|:---:|:---|:---|:---|---:|:---|
| 1 | TREE | 3 | 1 | 5+5+5−1 = 14 | S0 | — | Which lossy-link model reproduces the original trace and gives each sender a win under the same radio costs? |
| 2 | FIX | 1 | 4–5 | 5+5+5−2 = 13 | SD | 2 | Which hidden buffer states cost the remote controller deliveries or attempts at capacity at fixed redraw probability? |
| 3 | LAG | 3 | 2 | 5+5+4−1 = 13 | S1 | 3 | Can explicit ages for two remote controllers bound the tree controller’s deliveries when only the chosen link returns acknowledgements? |
| 4 | ACK | 1 | 3–4 | 5+5+4−1 = 13 | S1 | 3 | What throughput can a remote controller recover from delayed path receipts on independent link clocks? |
| 5 | DETECT | 3 | 3 | 5+4+5−1 = 13 | SD + S1 | 3 | At equal false-alarm rates, how many failures do a window, a backlog rule and an optimal detector incur before switching? |
| 6 | CLK | 1, 2 | 3–4 and 2a | 5+4+4−1 = 12 | S1 | 3 | On many parallel routes with independent clocks, how close does an occupancy-only queue sender get to live service? |
| 7 | RATE | 1 | 7 | 5+5+3−1 = 12 | S1 | 3 | At fixed redraw rate, what does a remote controller lose with aggregate departures instead of equally delayed per-route reports? |
| 8 | DEPTH | 3 | 4 | 4+4+5−1 = 12 | SD | 2 | How long does a cost change take to travel $k$ hops with and without timer resets, and how many deliveries do loops cost? |
| 9 | CROSS | 3 | 5–6 | 5+4+4−1 = 12 | S1 | 3 | When do delivery and attempts per delivery both favor the tree controller or the local queue sender after charging signalling and capping retries? |
| 10 | HARD | 1 | 8 | 4+3+5−1 = 11 | SD | 2 | How hard are throughput and zero-loss tests under interference, including on perfect graphs and graphs of bounded treewidth? |
| 11 | FIT | 2 | 2b | 4+3+4−1 = 10 | SD | 2 | Can a queue sender learn a low-cost mixture and meet its rate floor without knowing the redraw law? |
| 12 | SCALE | 1 | 3–4 | 4+3+4−1 = 10 | S1 | 3 | How does throughput of the remote controller change when storage grows with the mean redraw interval? |
| 13 | SET | 1 | 3, 6 | 3+3+4−1 = 9 | SD | 2 | Can a fixed refresh budget be allocated efficiently across series and parallel branches? |

Scores add unification, blocker removal and falsifiability, then subtract redundancy. Each component runs from 1 to 5. **The cutoff is 11 of 14.** Budgets count revisions. TREE is the S0 prerequisite for every branch. Its source checks and the S3 checks on the detection comparison belong to those tests.

TREE fixes the observations and costs shared by both senders. Among the ties at 13, FIX supplies exact finite checks, LAG connects the two controller models, ACK isolates independent clocks and DETECT compares switching rules. TREE and LAG occupy two of the first three places. FIX retains its penalty for familiar finite control machinery. The original FIX, ACK and CLK tests stand in full.

CLK separates the effect of clocks from the choice of sender. RATE tests a harder converse. DEPTH measures one source of delay before CROSS combines it with estimation and signalling. HARD clears the cutoff because a small conflict graph can decide whether a proposed test fails. FIT and SCALE each address one follow-up with an existing fallback or endpoint bounds. SET concerns a narrower allocation problem. All three keep their tests below the cutoff.


<details>
<summary>Original intake and earlier tests</summary>

## Owner intake · original before G0 scoring

These items were added by the owner after the cycle-eleven ranking and
are **unscored**. Score them with the usual rubric and merge them into
the queue below. Target 3 may take at most two of the top three places
in the next cycle. FIX, ACK and CLK keep their tests.

| ID | Target | Rung | Track | Question |
|:---:|:---:|:---|:---|:---|
| TREE | 3 | 1 | S0 | What is the smallest precise model of a tree controller with lossy links, immediate acknowledgements on the link in use, an estimate updated every $W$ attempts, broadcast route costs, a switching margin and a retry cap? |
| LAG | 3 | 2 | S1 | Can the tree controller be sandwiched between two remote controllers whose report ages are explicit functions of the window, smoothing weight, margin, beacon interval and hop distance? |
| DETECT | 3 | 3 | SD, S1 | After a link degrades, how many failed attempts does a windowed estimate with a margin spend before switching, against a backlog-differential rule and against the best change detector? |
| DEPTH | 3 | 4 | SD | How old is an advertised route cost $k$ hops from a change, and what do transient loops cost in deliveries? |
| CROSS | 3 | 5–6 | S1 | With acknowledgements on both sides, a retry cap and signalling charged in airtime, at what link coherence time does each sender win on both delivery and attempts per delivery? |
| RATE | 1 | 7 | S1 | At a fixed redraw rate, what is the sharp throughput cost of learning from aggregate departure counts compared with per-link reports? |
| HARD | 1 | 8 | SD | How hard is it to compute held throughput or to test for zero loss under interference, and which classes beyond matroids are tractable? |

### Decisive tests for the intake

1. **TREE.** Start from the [cycle-one estimator](nodes/hybrid/estimator.md), its [recovery analysis](nodes/hybrid/recovery.md) and the [paired simulator](scripts/experiments/network.py). Give each link two or more delivery probabilities on its own clock. Read protocol defaults from the primary sources. Reproduce the cycle-one trace as the degenerate case. Extend the simulator to the whole pipeline and to a queue sender that learns neighbours' backlogs only from their transmissions.
2. **LAG.** On one source with two sink-adjacent neighbours, bound the tree controller's deliveries above and below by [the report-only formula](nodes/proofs/age-payoff.md) at two explicit age vectors. Test whether the gap between them closes as the window shrinks. Acknowledgements cover only the link in use, so compare with [delayed receipts](nodes/proofs/age-receipt.md) on independent clocks, where clipping already fails.
3. **DETECT.** One link whose delivery probability drops once at an unknown time, one alternative of known quality. Compute the expected failed attempts before switching and the rate of false switches for the windowed rule as a function of $W$, $\lambda$ and $\theta$. A relay's backlog under steady arrivals follows the reflected recursion of a cumulative-sum detector. Test whether the backlog rule attains the optimal trade between detection delay and false alarms, and find the parameters at which the windowed rule matches it, if any.
4. **DEPTH.** A line of $k$ nodes with one alternative branch. Compute the delay before a node $k$ hops away changes its choice, with a fixed beacon timer and with a timer that resets on a large change.
5. **CROSS.** Use the simulator to map coherence time against $W$ and the beacon interval and record where the ordering changes on each metric. Then prove the boundary on the two-neighbour network.
6. **RATE.** On $d$ parallel routes with a common clock at fixed $r$, compare the best throughput with per-route reports at age $a$ against total departures at delay $a$. Test the form $\min(\alpha_i,\delta+\text{identification time})$ for an effective age, and look for a lower bound matching the $\sqrt r$ upper bound from [the block argument](nodes/proofs/age-payoff.md).
7. **HARD.** Reduce from hitting set or independent set to the zero-loss test on conflict graphs. Check whether the [pair test](nodes/sea/age-rank.md) is polynomial on perfect or bounded-treewidth conflict graphs.

## Cycle eleven · What can service observations recover?

The [standing targets](TARGETS.md) guide this queue. The tests below are open. Scores add unification, blocker removal and falsifiability, then subtract redundancy, each from 1 to 5. Admission starts at 11 out of 14. Budgets count revisions to the abstraction, with three for a structural argument (S1) and two for a direct calculation (SD).

| Rank | ID | Target | Rung | Score | Track | Budget | Question |
|---:|:---:|:---:|:---|:---|:---|---:|:---|
| 1 | FIX | 1 | 4–5 | 5+5+5−2 = 13 | SD | 2 | Which hidden buffer states force a loss in long-run deliveries or price at fixed redraw probability? |
| 2 | ACK | 1 | 3–4 | 5+5+4−1 = 13 | S1 | 3 | What is the exact value of delayed path receipts on independent link clocks? |
| 3 | CLK | 1, 2 | 3–4 and 2a | 5+5+4−1 = 13 | S1 | 3 | Do independent link clocks let queues approach live service on many parallel routes? |
| 4 | SCALE | 1 | 3–4 | 5+4+4−1 = 12 | S1 | 3 | How does held throughput vary when the number of buffers grows with the mean redraw interval? |
| 5 | FIT | 2 | 2b | 5+4+4−1 = 12 | SD | 2 | Can one sender learn a cheap mixture and meet its floor without knowing the redraw law? |
| 6 | SET | 1 | 3, 6 | 4+4+4−1 = 11 | SD | 2 | Can a fixed refresh budget be allocated efficiently across series and parallel branches? |

Launch FIX and ACK together. FIX supplies finite checks for the other feedback models. Its finite control problem uses familiar machinery, so it incurs a larger redundancy penalty. ACK isolates the obstruction from separate clocks before CLK introduces hidden storage. SCALE asks when growing storage itself changes the comparison. FIT has a law-independent fallback already. SET addresses a narrower class of networks.

### Decisive tests

Unless varied, use saturated sources, fixed finite networks, free changes, a stationary common copy-or-redraw mask, $b\ge2$ slots per epoch and $r\to0$ with $Er\to\infty$ over $E$ epochs.

1. **FIX · Test actual deliveries.** Fix $0<r<1$ and bounded integer ages, then take $E\to\infty$. With or without one-epoch exit receipts, replay commands up to the latest fully reported date to recover the queues there. Test whether that boundary state, the mask there and the subsequent window of commands and observations suffice for a finite Markov decision process. Certify equality to live control using reachable recurrent classes in which every chosen action has zero live Bellman slack on every compatible state. Check reachability from empty, including distinct closed classes. On the [fair pair and conflict star](nodes/oracles/age-robust.md) at $r=1/2,b=2$, first reproduce the two-epoch values. Then compare average deliveries and minimum attempts at capacity under ages $(0,1)$ versus $(0,2)$ on the pair and $(0,2,2)$ on the star. Does a [zero opportunity loss](nodes/oracles/age-census.md) survive the buffer dynamics?

2. **ACK · Recover the missing forecast.** On two unbuffered paths with two fair independent links each, redraw every bit on its own clock. Choose one path per epoch and receive its success $\ell$ epochs later, with $r\ell\to\delta\in(0,\infty)$ and no other reports. The [delayed receipt theorem](nodes/proofs/age-receipt.md) proves a strict loss against equally delayed link reports. Compute the exact optimum. Grant both path-success histories through the cutoff. After a path last went down, filter its number of working links on $\{0,1\}$ until it recovers. Test whether sparse scans of both paths attain that bound by controlling missed short outages and short recoveries. Check the limits as $\delta$ approaches zero and infinity against $7/16$ and $1/4$ respectively.

3. **CLK · Change only the clocks.** Keep the [many-route experiment](nodes/proofs/age-many.md), one entry per slot, unit buffers, occupancies alone and fixed entry and exit reliabilities $0<u,v<1$. Redraw each bit independently at rate $r$ per epoch. Take the traffic limit first and then $d\to\infty$. Test $1-Q_d=\Theta(d^{-1/2})$ against the common-clock ceiling $u$. In a window of scaled length $w$, an observed empty–full–empty sequence certifies a recent working entry followed by a working exit. Try periodic scans and select the route with the freshest such evidence. For the converse bound the time fraction with a recent pair by $O(dw^2)$ using the rate of fillings and the chance of a quick discharge. The key remaining test is whether long histories without a recent pair can still imply entry reliability $1-o(w)$.

4. **SCALE · Resolve intermediate growth.** Keep [parallel routes on a common clock](nodes/proofs/age-scale.md), with independent bits on each draw, equal scaled age $0<\alpha<\infty$, no receipts and one held route for all $b$ slots of an epoch. Let $d\to\infty$ jointly with $r\to0$, $dr\to\lambda\in(0,\infty)$ and $Er\to\infty$. Put $z=e^{-\alpha}$. Between $z+(1-z)uv$ and $z+(1-z)[uv+u(1-v)/b]$, compute the held limit and its crossing with queue rate $u$. Focus first on $\lambda uv<\alpha$. Track the time since each reported-live route was last used. Test whether selecting the least recently used of them maximizes admissions, or whether switching to a fresh relay with a failed report recovers enough storage to compensate. For fair links, $b=2$ and $\alpha=1$, check $\lambda=1,2,4$ against both endpoint bounds.

5. **FIT · Learn the rate before choosing the mixture.** Use reliable entrances, two hops, a matroid menu, known horizon and unknown full-support joint exit law and $r$. During a pilot rotate singleton tests, using retries at full relays. Let $N_n$ count observed changes on one regularly tested relay by epoch $n$. Try stopping at $n(1+N_n)\ge E$. Prove or refute both $n/E\to0$ and $nr\to\infty$ in probability. Estimate the law from complete scans and target the lower boundary in rate and failures of silence, fixed feasible sets and the [maximum-service policy](nodes/proofs/age-mask.md). Require vanishing floor shortfall and vanishing price excess over that known-law mixture at every fixed feasible floor, including capacity. Repeat the [misspecification tests](nodes/proofs/age-transfer.md) and count both misses and excess attempts.

6. **SET · Preserve the distribution of route quality.** Use one [committed path](nodes/proofs/age-series.md), independent fair edges, one draw and $k$ current reports chosen before observations. Other reports are uninformative. For each subtree and budget retain distributions of the best conditional path success. Combine independent children by product in series and maximum in parallel. Test whether discarding all but the highest mean loses value on small binary expressions. Then seek an additive $\varepsilon$ guarantee for [incremental service](nodes/proofs/age-refresh.md) in polynomial time for fixed $\varepsilon$. Try truncating powers of two below $\varepsilon/2$ and rounding probabilities with a total error budget across merges. Check against exhaustive subsets, including the two-path failure of diminishing returns.

## What cycle ten resolved

[Finite comparison](nodes/proofs/age-joint.md) · [General theorem](nodes/proofs/age-payoff.md) · [Proof and replay boundaries](nodes/oracles/age-audit.md)

**Owner action on the standing targets.** Please qualify the product sketches in [Target 1, rungs 2 and 3](TARGETS.md). The star loses $\min(P_{00},P_{11})$. The stated product is the appropriate branch under **posterior** independence. Independent fresh bits alone do not give this under a hidden common clock. Buffered rerouting can also require optimizing over schedules. For **Target 2, stage 2a**, replace the proposed uniform $c/(s_*\rho)$ against a full mask. It fails with independent routes as rank grows and even at rank one with correlation. The earlier notification theorem stands. The owner made both corrections in [TARGETS.md](TARGETS.md) on 2026-12-16.

| Prong | Target · rung | Evidence and result | Remaining budget |
|---|---|---|---:|
| B | 1 · 2 | [Conflict refutation](nodes/friction/age-circuit.md) and [census](nodes/oracles/age-census.md). Among 501,260,001 splits, 55,762,378 cost nothing. The circuit test misses 8,654,245 losses. The common-winner and pair tests agree throughout. | 2 |
| H | 1 · 1–4, 6 and 2 · 2a–2b | [Prior work](nodes/oracles/age-literature.md), partial. Static common actions, the matroid query test and the adaptive query count have direct precedents. No priority claim. | 2 |
| A | 1 · 1–2 | [Matroids and more general menus](nodes/proofs/age-structure.md). Exchange makes maximal prefixes maximum. A pair changes the rank increment exactly where stale uncertainty can matter. The convex latest-report formula can [fail with full histories](nodes/friction/age-history.md). | 2 |
| C | 1 · 3–5 | [Series and parallel](nodes/proofs/age-series.md), [shared buffers](nodes/proofs/age-payoff.md) and [many routes](nodes/proofs/age-many.md). The [posterior product fails](nodes/friction/age-product.md) on a common clock. The [growing graph calculation](nodes/proofs/age-scale.md) identifies two delay thresholds, the upper plateau and a scaled held price. The [queue price](nodes/proofs/age-log.md) diverges logarithmically near its ceiling. | 1 |
| D | 1 · 3–5 and 2 · 2a | [Robustness](nodes/oracles/age-robust.md) and [delayed receipts](nodes/proofs/age-receipt.md). The effective report ages are clipped by the delay of total departure receipts for fixed common-clock plants. The [finite comparison](nodes/proofs/age-joint.md) survives charging each monitored bit. Even its throughput ordering reverses with one service bit per epoch. | 2 |
| E | 1 · 6 | [Refresh](nodes/proofs/age-refresh.md). A fixed greedy choice can fail despite optimal tie breaking. Conditional greedy is exact for a one-draw adaptive matroid budget. Conflict graphs have no positive universal fixed greedy factor. | 2 |
| F | 2 · 2a | [Full-mask counterexamples](nodes/friction/age-mask.md) and [replacement theorem](nodes/proofs/age-mask.md). Bound $(1-s_*)/(s_*t)$ under a conditional success floor $t$ on private multihop matroid routes with reliable entrances. Exact two-hop symmetric quota premium, including $173/275$ at capacity on the three-relay law. | 2 |
| G | 2 · 2b | [Transfer experiment](nodes/proofs/age-transfer.md). Twenty-four of 48 transfers miss the floor, all following optimistic assumptions. The stage remains open. | 2 |

Budget revisions separate posterior from deterministic convexity on A, replace the product and then the fixed-path abstraction on C, and replace the inverse-rate target on F. No active branch carries over. The new first step is **FIX** at S0. The earlier price-program ranking stays archived.

<details>
<summary>Cycle ten intake and earlier rankings</summary>

## Cycle ten · G0 priorities

Score unification + blocker removal + falsifiability − redundancy, each from 1 to 5. Admission requires 11 out of 14. Budgets count revisions to the abstraction. Ties favor work that unlocks other tests, then the primary target.

Launch B and H first. One survey covers both targets while the census supplies independent tests for A and E. The earlier finite price questions retain their scores and tests in the archived queue.

| Rank | ID | Target | Rung | Score | Track | Budget | Decisive task |
|---:|:---:|:---:|:---|:---|:---|---:|:---|
| 1 | B | 1 | 2 | 5+5+5−1 = 14 | SD / oracle | 2 | Enumerate current and stale splits in downward-closed families. Test the conflict star and a common optimal choice for all stale realizations. |
| 2 | A | 1 | 1–2 | 5+5+5−1 = 14 | S1 | 3 | Derive held capacity, the greedy order and the circuit criterion for matroids. Prove or refute the replacement criterion beyond matroids. |
| 3 | C | 1 | 3 | 5+5+4−1 = 13 | SD → S1 | 3 | Compute one buffered path and two parallel paths. Identify when a product of link posteriors predicts delivery and when buffers change the law. |
| 4 | F | 2 | 2a | 5+5+4−1 = 13 | S1 | 3 | Compare queue feedback with the full mask over the rate–price curve. Test a rank-independent premium for independent and correlated exits. |
| 5 | E | 1 | 6 | 5+4+5−1 = 13 | SD | 2 | Prove a greedy refresh guarantee on matroids. Use B’s census to test diminishing returns and greedy performance beyond them. |
| 6 | D | 1 | 4 | 5+4+4−1 = 12 | SD | 2 | Price occupancy signalling, allow held acknowledgements and test finite horizons at fixed redraw probability, varying one assumption at a time. |
| 7 | H | 1, 2 | 1–4, 6 and 2a–2b | 5+5+3−1 = 12 | SD | 2 | Compare both targets with prior work on delayed scheduling, information age, probing, information prices and stale load balancing. Match assumptions before discussing novelty. |
| 8 | G | 2 | 2b | 4+4+4−1 = 11 | SD | 2 | Measure loss and delivery-floor violations under misspecified reliability. Identify what a parameter-free queue policy must learn. |

<details>
<summary>Archived pre-redirect ranking and prior queues</summary>

## Cycle ten · When do queue observations suffice for exact prices?

An [undetected redraw](causeways/return.md) can erase what the sender
knows about a relay it has stopped using. With correlated exits this
can change the best attainable price. The first question asks whether
independence and a common success probability prevent that loss.

Scores add unification, blocker removal and falsifiability, then subtract
redundancy, each on a 1–5 scale. Admission starts at 11. S1 starts with
a structural argument and SD with a direct calculation. Budgets count
revisions to the abstraction.

| Rank | Question | Score | Track | Budget |
|---:|---|---|---|---:|
| 1 | Does the labelled program give the whole queue price curve on every graph with independent, equally reliable exits? | 5+5+5−1 = 14 | S1 | 3 |
| 2 | Can a sender price every delivery floor when a silent redraw changes the conditional law of an unused exit? | 5+5+4−1 = 13 | S1 | 3 |
| 3 | Does the total benefit of a redraw announcement decay exponentially in rank, uniformly over prices? | 5+5+4−1 = 13 | S1 | 3 |
| 4 | When does an extra relay lower the price for one flexible source competing with many pairs? | 5+4+5−1 = 13 | SD | 2 |
| 5 | What does an observed change reveal when overlapping groups refresh on different clocks? | 5+5+4−1 = 13 | S1 | 3 |
| 6 | Does high demand change the first report age at which queues beat every eligible held policy on both measures? | 5+4+5−1 = 13 | S1 | 3 |
| 7 | How large a reward is needed to make full capacity optimal on every graph? | 5+4+4−1 = 12 | S1 | 2 |
| 8 | Can an optimal opener require four successive slots of decisions? | 4+4+5−1 = 12 | SD | 2 |

### Decisive tests

Use the [matching queues](nodes/proofs/matching-queue.md) with free
changes, optional idling, unit buffers, automatic retries and terminal
recovery. At each epoch boundary redraw with probability $r$, otherwise
copy. Unless varied, each common draw gives independent exits with
working probability $s$, and $q=1-s$. Use $s=1/2$ for numerical
examples. Take $r\to0$ and $Er\to\infty$ at fixed graph and $b\ge2$
slots per epoch. Write $M$ for matching rank, $y$ for expected deliveries
and $f$ for expected failed exits per slot, omitting rejected first hops.
The score is $\lambda y-f$. Price at a positive rate is $2+f/y$.

1. **Independent exits on the whole curve.** Compare the hidden
   [labelled bound](nodes/proofs/multi-graph.md) with the best queue
   score for $q/s<\lambda<bq/s$. Silence suffices below this interval,
   and at its upper end the [flag comparison](nodes/proofs/return-flag.md)
   already gives equality. A proof for all these supports gives the
   whole price curve by convexity.

   At a tight hold with failed and live marks $(F,L)$ let $P$ be its
   union of working tests. After silence, can tight probes from
   $L\setminus P$, continuing on success alone, restore the same hold
   from $(F,P)$? Try selecting a closed family of tight decisions
   reachable after startup. Test whether the [loss from forcing one
   probe](nodes/sea/return-probe.md) can pay for all later tests avoided
   by a successful retry. A bound below break-even cannot settle this
   case. The [190-label reversal](nodes/friction/return-low.md) occurs
   where silence already attains the optimum.

   Two theorems constrain any counterexample. At fair exits it needs
   [rank at least six](nodes/proofs/return-rank.md) and [at least two
   spares](nodes/proofs/return-spares.md). At rank six the
   [earlier sends argument](nodes/proofs/return-rank.md#earlier-sends-when-the-slope-is-high)
   gives equality already at $\lambda\ge b/2$. Start at eight labels,
   rank six, $b=3,10$ and $1<\lambda<b/2$. Test whether moving
   one extra test to opening improves the cutoff to $b/4$ at rank
   six. With a nonempty opening the probability of agreement is at
   most one half. With an empty one the working label itself adds
   another send. Compare six sources with neighborhoods $AB,BC,CD,DE,EF,FGH$
   against two copies of $AB,BC,CD$ with disjoint labels on one clock.
   Both have rank six. Exploit symmetry and omit complete graphs.
   At $s=9/10$ a counterexample needs at least 24 labels. The prior
   [small-matroid census](nodes/oracles/return.md) and $DEF,BCF,ACE$
   are controls. They can still refute stronger claims about forcing
   particular probes.

   At the first unresolved rank try a schedule with an initially
   empty send set followed by a full basis. An opener mismatch
   still forces every test in its batch. Can the [paired-tree
   comparison](nodes/sea/return-rank.md) charge excess tests to the
   compulsory tests that the old schedule would make on the same
   fresh draw? Alternatively, use the expected number of labels
   discovered before the first tight hold to bound the conditional
   cost of finishing the mask when one specified relay works.
   A gap needs a converse against all policies, including those that
   avoid the troublesome state.

2. **Exact prices with correlated draws.** On $AB,C$ put probability
   $1/32$ on each mask except the three two-live masks, each of which
   has probability $9/32$. At $b=10$ the [strict gap](nodes/proofs/return-gap.md)
   at $\lambda=2$ gives score $285/128$ and a supporting point
   $(y,f)=(783/512,213/256)$. Recover the exact price $664/261$ there
   and the two-slot support $377/176$. Is the price at $7809/5120$
   strictly above the proved lower bound $348/137$? Find the least
   prices at $3/2$ and $25/16$, then the entire curve.

   Starting with $A,B$ known working, compare repeating one label,
   rechecking the other, and testing $C$ after $\lceil\alpha/r\rceil$
   epochs without a visible change. Include $\alpha=0$ and indefinite
   waiting. Can a finite system of inequalities fully account for
   these indistinguishable histories, or is there a range with a
   strictly curved boundary? For a converse keep the simultaneous
   opening observations and charge a lost decision only once. Use
   the [convergent finite experiments](nodes/proofs/multi-limit.md)
   as independent bounds. Vary the mixture of independent fair bits
   and a uniform two-live mask to locate the first strict loss.

3. **Uniform value of an announcement.** Write $G^+,G^-$ for scores
   with and without a flag just after opening. For fixed $s,b$, do
   some $C,c>0$ bound $G^+-G^-\le C e^{-cM}$ for every graph and
   every $\lambda\ge0$? The [current bounds](nodes/proofs/return-flag.md)
   give $1/s$ uniformly and
   $$
   (q/s)M(1-sq)^{\lceil G^+/(\lambda+q/s)\rceil}.
   $$
   A fixed basis gives $G^+\ge sM(\lambda-q/s)$ above break-even.
   The unresolved range has $\lambda\downarrow q/s$ as $M$ grows.

   Try $\lambda=q/s+x/M$ and $q/s+x\log M/M$ at $x=1,4$.
   Test $K_{M,2M}$ and copies of $K_{2,3}$ on one clock. Can the
   [stopping estimate](nodes/sea/return-mass.md) be strengthened
   using a lower tail bound for the number of labels actually tested
   by an optimal announced policy? A lower example must separate
   the two optimal scores. The loss of one candidate simulation
   does not suffice. Also compare the largest failure-cost difference
   at a common delivery rate by supporting lines.

4. **A family of asymmetric graphs.** Give source $j$ its own pair
   $A_j,B_j$ for $1\le j\le m$. One more source can use any $A_j$
   or the label $E$. At fair exits the capacity without $E$ is
   $Y_0=3m/4+1-(3/4)^m$. Each nonempty pair supplies one match,
   and a pair with both exits working supplies the extra match.
   Adding $E$ raises capacity by $(3/4)^m/2$.

   Let $b_m$ be the first integer epoch length at which $E$ strictly
   reduces price at $Y_0$. Recover [the two-pair threshold](nodes/proofs/return-frontier.md)
   $b_2=18$ and the first saving above $8719/4608$ at that length.
   Use permutations of the pairs to test $m=3,4$. Must $b_m$ be
   finite? Does it grow even as the capacity increment shrinks?
   Check whether a smaller common floor can benefit earlier. A
   deletion certificate must bound every schedule on the larger
   graph to establish that access to $E$ has no value.
   In parallel compare the [joint crossing ages](nodes/proofs/return-delay.md).
   At $m=2$ and ten slots the crossing more than doubles. Can a
   relay that helps both controllers ever move that threshold earlier?
   Test whether the price saving at the old held capacity exceeds
   the cost of matching the higher new held rate.

5. **Overlapping redraws.** On $K_{2,3}$ refresh $ABC$ with
   probability $u$ conditional on a redraw, and $AB$ or $BC$ with
   probability $(1-u)/2$ each. Keep every other bit. A change at
   $A$ certifies a new $B$, while a change at $B$ alone can leave
   the refreshed neighbor uncertain. Compare $u=0,1/2,1$ with a
   controller told the set after opening. At $u=1$ recover the
   [single-clock score](nodes/proofs/multi-four.md) $67/256$ for
   $b=10$, $\lambda=63/50$, and price $107/35$ for $b=3$ at $5/4$.

   Use [mixed report ages](nodes/proofs/multi-mixed.md) as a check.
   At scaled age $\alpha$ the survival factors are
   $e^{-(1+u)\alpha/2}$ for $A,C$ and $e^{-\alpha}$ for $B$.
   Verify held capacity $1+3e^{-(1+u)\alpha/2}/8$. A queue converse
   must preserve information about the unrefreshed labels.

6. **When demand binds.** On $K_{2,4}$ at ten slots the
   [joint crossing](nodes/proofs/multi-cross.md) for floors through
   $1.492$ lies between $0.104401845490$ and $0.104401845491$.
   Does the same threshold work at $3/2$? Compare the least
   eligible held price with the [queue price](nodes/proofs/multi-four.md)
   at held capacity. Track the two positions and their last use
   times in the [reservation policy](nodes/proofs/spare-plateau.md)
   at scaled ages $1/10,21/200,1/8$. If shorter protection helps,
   bound the price over every held rule meeting the floor.

7. **The final slope.** For fixed $s,b$ let $Y$ be the expected live
   matching rank. How large over graphs can the least slope with an
   attaining policy at $Y$ be? The [uniform upper bound](nodes/proofs/return-flag.md)
   is $\max(b,1+1/s)q/s$. Test its dependence on $b$ separately
   from its dependence on $s$. Use $K_{1,d}$, $K_{m,2m}$ and the
   asymmetric family in question 4. On $K_{2,4}$ recover the
   [cost at capacity](nodes/proofs/multi-uniform.md) $f=1377/728$.
   A lower example needs both a certified endpoint cost and a cheaper
   policy at a nearby lower rate.

8. **Length of an opener.** On $K_{3,6}$ compare every strictly
   increasing [opening string](nodes/proofs/multi-uniform.md) with
   those of length at most three. Only $0,1,2,3$ is longer. Search all
   prices and vary $1/b$, including zero as a limit. If omitting the
   fourth decision hurts, identify the first integer $b$ and the
   affected rates. Recover the [three-slot breakpoint](nodes/proofs/multi-four.md)
   $b=145$ on $K_{2,4}$. If the longer string is redundant, vary
   the number of spares at fixed rank three.

## What the ninth cycle resolved

* **Whole graph classes.** The [rank](nodes/proofs/return-rank.md)
  and [spare-count](nodes/proofs/return-spares.md) arguments prove
  exact queue prices for all fair graphs through seven relays and for
  all graphs through five simultaneous sends with fair exits. At 90%
  reliability those ranges reach 23 relays and 13 simultaneous sends.
  A [weighted condition](nodes/proofs/return-unequal.md) covers some
  graphs with unequal probabilities.
* **Report delay.** With three sources the [fifth relay](nodes/proofs/return-delay.md)
  can move the age for a joint win from 2.95% to 7.06% of a mean
  redraw interval. The result at ten slots is sharp at a required
  rate of 1.8 deliveries per slot.
* **A strict loss on correlated exits.** On three labels a local
  return fails for every length tested. Through nine slots the state
  can be avoided. Ten is the first length at which the
  [best queue score](nodes/proofs/return-gap.md) falls short of the
  labelled bound, by $3/5120$ at $\lambda=2$. The proof charges
  decisions the sender cannot distinguish over successive redraws.
* **A fifth relay.** The [exact graph calculator](nodes/proofs/return-frontier.md)
  verifies supporting lines, stationary frequencies and playable
  schedules on small graphs. For $AB,CD,ACE$ at ten slots the fifth
  exit raises capacity without lowering any price feasible without it.
  The first strict saving occurs at eighteen slots.
* **Independent exits.** The [finite tests](nodes/oracles/return.md)
  cover all 21 and 60 loopless matroids on five and six labels up
  to relabelling. [Unequal probabilities](nodes/oracles/return.md)
  or a [low reward](nodes/friction/return-low.md) can reverse
  monotonicity. Neither reversal gives a gap in optimal queue score.
* **Announcements.** With independent, possibly unequal probabilities,
  the [total score gain from a redraw flag](nodes/proofs/return-flag.md)
  is bounded independently of rank. At any feasible positive floor
  $\rho$ the price difference is at most $1/(s_*\rho)$, using the
  smallest live probability $s_*$. At capacity the difference is
  zero and the price is independent of the number of slots per epoch.

## Archived priorities

The [working shortlist](#cycle-nine-working-queue) and the full prior
ranking follow. The earlier questions on the sharp joint crossing age,
source-specific floors and the oldest report's price remain open with
their previous tests and scores.

<details>
<summary>Ninth-cycle shortlist and earlier research queues</summary>

## Cycle nine working queue

The first question carries over from the previous ranking. A proof would
turn one finite program into a price formula for every matching graph.
The direct calculation tests whether the same argument survives unequal
neighborhoods. Scores add unification, blocker removal and falsifiability,
then subtract redundancy, each on a 1–5 scale. Admission starts at 11.
S1 starts with a structural argument and SD with a calculation. Budgets
count revisions to the abstraction.

| Rank | Question | Score | Track | Budget |
|---:|---|---|---|---:|
| 1 | Can every relay matroid attain the hidden-redraw bound? | 5+5+5−1 = 14 | S1 | 3 |
| 2 | What is the exact price of using the relay shared by two circuits? | 5+4+5−1 = 13 | SD | 2 |
| 3 | Which return arguments survive dependence within a fresh mask? | 5+5+4−1 = 13 | S1 | 3 |
| 4 | Can the total benefit of a redraw flag stay bounded at every rank? | 5+4+4−1 = 12 | S1 | 2 |

Use the [labelled program](nodes/proofs/multi-graph.md) with free changes,
optional idling, mandatory retries and terminal recovery. The sender sees
the queues. For $b$ slots per epoch take $r\to0$ and $Er\to\infty$.
Maximize $\lambda y-f$ for deliveries $y$ and failed exits $f$ per slot
in expectation. Use independent fair exit bits on each common draw unless
specified.

1. **Return after silence.** A tight hold at failed and live marks $(F,L)$
   uses $P\subseteq L$. An undetected draw leaves $(F,P)$. Is that hold
   still tight, possibly after tight probes from $L\setminus P$ continued
   on successes? Test monotonicity in $L$ first. Isolate the value of an
   extra failed resident whose success could cancel later tests. Extend
   the [four-label checks](nodes/oracles/multi-return.md) through six
   labels, varying $s$ over $1/4,1/2,2/3,9/10$ and including matroids
   beyond matching graphs.
2. **Asymmetric prices.** On $AB,CD,ACE$ at $b=10$ recover the
   [two-round loss](nodes/friction/multi-basis.md) of $359/8000$ for
   probing $E$ first and the stationary support $1069/2400$ at
   $\lambda=63/50$. Identify the rates on this supporting line and
   compare with removing $E$. Find where access to $E$ first reduces
   price at a rate feasible on both graphs. A one-time bias loss does
   not settle this comparison.
3. **Correlated exits.** Mix the fair product law with a shared fair bit
   copied to every label. Also mix it with a uniform mask of fixed live
   count. Use mixture weights $1/4,1/2,3/4$ on $K_{2,4}$ and $AB,CD,ACE$.
   Separate failure of monotonicity from failure of every tight return.
   A strict gap in support requires a converse for all policies, for
   example via the [finite experiment](nodes/proofs/multi-limit.md).
4. **Total value of information.** Can a bound on the cost of continuing
   after an unchanged opener remove the logarithm in the
   [monitor bound](nodes/proofs/multi-alarm.md)? Fix $b=10$ and
   $\lambda=63/50$. Recover the [two-group comparison](nodes/proofs/multi-twin.md)
   and test growing numbers of groups on one clock. Compare the total
   loss before dividing by rank. A lower bound must include policies
   that deliberately move tests earlier.


## Cycle nine · What can a sender infer when only some tests change?

Score unification, blocker removal and falsifiability from 1 to 5,
then subtract redundancy on the same scale. Admission starts at 11.
The budget counts revisions to the abstraction. S1 begins with a
structural argument and SD with a direct calculation.

| Rank | Question | Score | Track | Budget |
|---:|---|---|---|---:|
| 1 | Can every relay matroid attain the finite price bound after an undetectable redraw? | 5+5+5−1 = 14 | S1 | 3 |
| 2 | What does an observed change reveal when overlapping sets of relays redraw on different clocks? | 5+5+4−1 = 13 | S1 | 3 |
| 3 | Does high demand move the first age at which one queue policy beats all eligible held policies on both measures? | 5+4+5−1 = 13 | S1 | 3 |
| 4 | How large can the total value of a redraw announcement be as matching rank grows? | 5+4+5−2 = 12 | S1 | 2 |
| 5 | Can an optimal opener require four successive slots of decisions? | 4+4+5−1 = 12 | SD | 2 |
| 6 | What is the sharp universal upper bound on the joint crossing age? | 5+4+4−1 = 12 | S1 | 2 |
| 7 | When do individual source floors distinguish graphs with exactly the same feasible relay sets? | 5+4+4−2 = 11 | SD | 2 |
| 8 | Can delaying only the oldest report raise the minimum price without lowering throughput? | 5+4+4−2 = 11 | SD | 2 |

### Decisive tests

Use the [shared-observation model](causeways/multi.md) with free matching
changes, optional idling, unit buffers, automatic retries and terminal
recovery. Unless varied below, draw independent fair bits on a common
redraw, take $r\to0$ and $Er\to\infty$ at fixed graph and epoch length
$b$, and write $y,t$ for expected deliveries and attempts per slot. Put
$f=t-2y$. A supporting price $\lambda$ rewards $\lambda y-f$.

1. **Returning after silence.** Start from the [labelled program](nodes/proofs/multi-graph.md).
   With failed and live marks $(F,L)$, a tight hold tests a union
   $P\subseteq L$ of working labels. A fresh draw matching every test
   returns true marks $(F,P)$ while the sender still remembers $(F,L)$.
   Is there always an optimal choice of rows such that tight probes
   from $L\setminus P$, continued on success alone, make the same
   hold tight again? First test the stronger inequality
   $V(F,L)\le V(F,L\cup\{i\})$ for every unmarked $i$. It would
   suffice with zero extra probes.

   Extend the [four-label enumeration](nodes/oracles/multi-return.md)
   to five and six labels, then go beyond matching graphs to other
   finite matroids. Include the neighborhoods $AB,CD,ACE$ at $b=10$
   and $\lambda=63/50$. There the [first probe of E](nodes/friction/multi-basis.md)
   loses $359/8000$ in the two-round recursion despite belonging to
   a basis. Vary success probability through $1/4,1/2,2/3,9/10$.
   A failed monotonicity test still leaves the weaker return test.
   To claim a strict price gap, separate the bound from all attainable
   queue scores using an independent converse or the
   [convergent finite experiment](nodes/proofs/multi-limit.md).

2. **Overlapping shocks.** On $K_{2,3}$ start with independent fair
   bits. At each epoch boundary leave all bits alone with probability
   $1-r$. Otherwise refresh $ABC$ with probability $u$, and $AB$ or
   $BC$ with probability $(1-u)/2$ each. Resample only the named bits,
   independently. The current mask still has the product law. A change
   at $A$ certifies a new bit at $B$. A change at $B$ alone need not
   reveal which neighbor was refreshed.

   Compare with the [mixed-age order](nodes/proofs/multi-mixed.md) on a single clock.
   Test $u=0,1/2,1$ at $b=3,10$. Recover $107/35$ attempts per delivery
   at floor $5/4$ for $u=1,b=3$ and [the single-circuit score](nodes/proofs/multi-twin.md)
   $67/256$ at $u=1,b=10,\lambda=63/50$. With dated reports at common
   scaled age $\alpha$, check the [posterior capacity calculation](nodes/proofs/aged-graph.md)
   using survival factors $e^{-(1+u)\alpha/2}$ for $A,C$ and
   $e^{-\alpha}$ for $B$. Compare the predicted capacity
   $1+3e^{-(1+u)\alpha/2}/8$ with a direct matching calculation.
   A queue converse must retain information about labels outside the
   refreshed set. Compare to a controller told the refreshed set only
   after opening and bound any gap caused by not seeing it.

3. **When demand binds.** For fair $K_{2,4}$ at $b=10$, the
   [joint crossing](nodes/proofs/multi-cross.md) for floors through
   $1.492$ lies between $0.104401845490$ and $0.104401845491$.
   At that age the held capacity exceeds $3/2$. So does the
   live-report ceiling $13\beta/8$, where $\beta=(1+e^{-\alpha})/2$.
   The proved reservation guarantee falls short of $3/2$.
   Does the same crossing apply at this higher floor?

   Track both protected positions and the times since their last
   uses in the [reservation policy](nodes/proofs/spare-plateau.md).
   With $a=\lceil\alpha/r\rceil$ test $\alpha=1/10,21/200,1/8$.
   Compare early release, shorter protection and selecting a
   reported-dead relay. If full protection loses, bound the extra
   cost for **all** [held policies](nodes/proofs/matching-held.md)
   meeting the floor. Compare their cheapest price with the
   [queue price](nodes/proofs/multi-four.md) at held capacity.
   Retain the [three-relay control](nodes/proofs/spare-held.md) at $5/4$
   and its unresolved upper end of the reservation interval.

4. **Total value of a flag.** At fixed $s,b,\lambda$ let $G^+,G^-$ be
   the optimal scores with and without a common redraw announcement
   after the opener. Take the rare-redraw limit before growing the
   matching rank $M$. Can the [monitor bound](nodes/proofs/multi-alarm.md)
   on $G^+-G^-$ be reduced from $O(\log M)$ to a constant for every
   graph? Test $K_{M,2M}$, overlapping neighborhoods and disjoint
   copies of $K_{2,3}$ on a common clock. Use $b=10,\lambda=63/50$
   with fair exits to recover the [two-group difference](nodes/proofs/multi-twin.md)
   $131/250-222785631931/425264384000$.

   Try using outcomes that an optimal announced policy would have
   tested anyway. Small openers may be rare even when deliberate
   waiting is optimal. A growing lower bound must apply to every
   queue policy, including ones that move tests earlier to gain
   information. Report the unnormalized loss as well as the loss
   per matched source.

5. **Four decision slots.** On fair $K_{3,6}$ use the
   [two-count program](nodes/proofs/multi-uniform.md) to compare all
   opening strings against those of length at most three. The only
   longer strictly increasing string is $0,1,2,3$. The first zero
   allows the automatic retries to speak alone. Search the entire
   price curve and vary $1/b$, including its zero limit. If there is
   a strict gain, identify the first integer $b$, the rates needing
   that string and the support loss on forbidding it. Check all
   competing rows at the proposed endpoints. Recover the
   [three-slot breakpoint](nodes/proofs/multi-four.md) at $b=145$ on
   $K_{2,4}$. If the fourth slot is redundant on six labels, vary
   the number of spares at fixed rank three.

6. **Worst delay for simultaneous gains.** For graphs with a usable
   spare, use the root $Q(H(\alpha_J))=P_s(\alpha_J)$ in the
   [general crossing theorem](nodes/proofs/multi-cross.md). Is
   $\sup\alpha_J\le\log 2$ over all finite graphs, common live
   probabilities and epoch lengths? The current bound is one.
   It suffices to test $b=2$ by repeating successful admissions.
   Start with $K_{1,d}$ at $s=1/d$ and $K_{m,2m}$ at $s=1/2$.
   Use the [capacity search](nodes/proofs/multi-uniform.md) to
   bound the endpoint price independently. Compare it with cheaper
   partial searches at the held capacity. A lower example needs
   a supporting price converse, since an expensive capacity policy
   can be beaten at a smaller rate. Use a floor below $s^2M$.

7. **Which source gets served?** Compare $K_{2,4}$ with source
   neighborhoods $ABC,ABD$. Every pair is matchable in both graphs.
   At $b=10$ the aggregate price for $3/2$ is
   [332375/107586](nodes/proofs/multi-four.md). Try source floors
   $(7/8,5/8)$ and $(3/4,3/4)$. In the sparse graph the first target
   $7/8$ already equals the chance of seeing a live exit among $ABC$.
   Can the aggregate optimum serve that source whenever possible?
   Count the source identity of every resident at recovery. For a
   strict loss, give a separating weighted support over all schedules
   and assignments. Recover the [basic-price source region](nodes/proofs/matching-queue.md)
   and the three-relay tests in the archive.

8. **The price of the last report.** The [exact mixed-age law](nodes/proofs/multi-mixed.md)
   gives the oldest report zero weight in maximum throughput. Does it also have
   zero value at a binding transmission budget? Take fair $K_{2,3}$ at
   $b=10$ with survival factors $(1,1/2,z)$ for $0\le z\le1/2$.
   Capacity stays at $21/16$. Compare minimum attempts per delivery at
   $1,5/4,13/10$. A proof of dependence needs a feasible policy at one age
   and a lower bound for every eligible controller at another. A proof of
   independence needs to simulate the missing report while accounting for
   returns to previously selected full queues. Contrast two almost current
   reports, which make the oldest irrelevant to throughput even at $11/8$.

## What the eighth cycle resolved

* **Mixed report ages.** On arbitrary matching graphs with independent
  common-probability bits a [single greedy order](nodes/proofs/multi-mixed.md)
  maximizes held live opportunities at every delay profile. A strict loss
  of limiting throughput occurs exactly when two positive scaled delays
  share a circuit. The gain from making a subset of reports current has
  diminishing returns.

* **Two groups.** On two copies of $K_{2,3}$ at ten slots, the
  [optimal common-clock score](nodes/proofs/multi-twin.md) at
  $63/50$ exceeds $4191/8000$ by $252763/425264384000$.
  Observing the third automatic retry in a full group accounts
  for this last improvement over comparing two tests per group.
* **More spares.** The [complete graph program](nodes/proofs/multi-uniform.md)
  works at every rank and number of relays for independent common-$s$
  bits. On [four fair exits and two sources](nodes/proofs/multi-four.md),
  the chord between full searches on three and four labels first loses
  at six slots. The fourth relay helps below $11/8$ from ten slots.
  A third decision slot becomes necessary at certain rates from
  145 slots onward.
* **Arbitrary graphs.** The [finite approximation](nodes/proofs/multi-limit.md)
  covers arbitrary joint draws with positive live marginals. The
  [smaller linear program](nodes/proofs/multi-graph.md) gives a
  converse and a sufficient return test for attaining it without
  a flag. Universal attainment remains open. The
  [monitor argument](nodes/proofs/multi-alarm.md) bounds the benefit
  of revealing redraws as rank grows.
* **Delayed control.** With independent common-$s$ bits on any fixed
  graph with a usable spare, the [joint age threshold](nodes/proofs/multi-cross.md)
  for the proved floor range is strictly below one mean redraw interval
  and below the age at which the held price bound plateaus.

## Archived priorities

The [working shortlist](#cycle-eight-working-queue) and the full
previous queue follow. The two concrete graph questions were resolved.
The general return problem continues as question 1. Items 3–7 in the
previous full queue retain open cases, including finite recovery,
correlated exits and fixed persistence.

<details>
<summary>Eighth-cycle shortlist and earlier research queues</summary>

## Cycle eight working queue

Score unification, blocker removal and falsifiability from 1 to 5, then subtract redundancy on the same scale. Admit at 11. Retain the first two questions from the frontier and add a graph question that tests both. Ties favor the earlier entry. S1 starts with a structural argument. The budget counts revisions to the abstraction.

| Rank | Question | Score | Track | Budget |
|---:|---|---|---|---:|
| 1 | How much do two groups competing for their own spare relays save by sharing queue observations? | 5+5+5−1 = 14 | S1 | 3 |
| 2 | Can a finite linear program price hidden redraws on any matching graph and locate the report age for simultaneous gains in rate and cost? | 5+5+5−1 = 14 | S1 | 3 |
| 3 | On a complete graph with two spare relays, when should the sender try the second spare? | 5+5+4−1 = 13 | S1 | 3 |

Use free matching changes, optional idling, mandatory retries and independent exit bits of common success probability $s$ on a shared redraw. Take $r\to0$ and $Er\to\infty$ at fixed epoch length $b$. Write $y$ for deliveries per slot, $t$ for attempts per slot and $f=t-2y$ in expectation, including terminal recovery. Use $s=1/2$ in the two examples.

1. **Two circuits on one clock.** Take two disjoint copies of $K_{2,3}$ with $b=10$. Bound the best $(63/50)y-f$ between $4191/8000$ and $131/250$. In each group try the spare after one failure and compare two tests in the other opener with their previous outcomes. Check what happens when both groups see unchanged queues. Can a third automatic retry improve the lower bound? Charge all local attempts and allow the other group to use the information. Recover the upper target with flags after opening and $67/128$ with separate independent redraw clocks.
2. **Price the whole graph.** Replace each action by the set of vacant relays it covers. Test whether a finite set of frequencies can represent both routine service on copies and the decisions forced by an undetectable redraw. Require a converse for history-dependent policies and a queue-only realization of every claimed optimum. Recover the known one-spare boundary and test disconnected and overlapping circuits at a common supporting slope.

   Let $M$ be the matching rank and $Y$ the expected live rank. At common scaled age $\alpha$ the held capacity is $H=sM+e^{-\alpha}(Y-sM)$. Compare the least queue price at $H$ with the held price bound. Test uniqueness of the crossing when $Y>sM$, determine which floors admit both held witnesses and handle $Y=sM$ separately.
3. **Two spares in one group.** On $K_{2,4}$ test $b=3,9,10,17,18$. Compare the best three-label strategy through $11/8$ with four-label policies, then test the chord to full search at $13/8$. Certify the endpoint cost and check $5/4$ and $3/2$ separately. Price stopping after three distinct tests, including a possible return to a working fourth relay. Compare to the two circuits to distinguish competition for a source from information about the clock.

## Cycle eight · How much is a shared observation worth?

Score unification, blocker removal and falsifiability from 1 to 5,
then subtract redundancy on the same scale. Admission starts at 11.
The budget counts revisions to the abstraction. S1 starts with a
structural argument and SD with a direct calculation.

| Rank | Question | Score | Track | Budget |
|---:|---|---|---|---:|
| 1 | When two groups of sources compete for their own spare relays, how much does sharing queue observations save? | 5+5+5−1 = 14 | S1 | 3 |
| 2 | On a complete graph with two spare relays, when should the sender try the second spare? | 5+5+4−1 = 13 | S1 | 3 |
| 3 | At what report delay does reserving a source stop attaining the minimum price, and what replaces it? | 5+4+5−1 = 13 | S1 | 3 |
| 4 | How long must a finite run last for the ten-slot saving to survive startup and terminal recovery? | 5+4+5−2 = 12 | SD | 2 |
| 5 | For three correlated fair exits, when is a favorable third observation enough to bring the price below three? | 5+5+4−2 = 12 | S1 | 2 |
| 6 | When do individual source guarantees change the price on graphs with the same matchable relay sets? | 5+4+5−2 = 12 | S1 | 2 |
| 7 | At fixed persistence, does the limiting queue cost above half rate have a single linear segment in attempts per offer? | 5+4+4−2 = 11 | SD | 2 |

### Decisive tests

For the graph questions, start with the [one-spare model](causeways/spare.md).
Use free matching changes, idle sources allowed and mandatory retries.
Unless specified, use independent fair exit bits on a common redraw,
$r\to0$ and $Er\to\infty$. Write $y$ for expected deliveries per slot,
$t$ for attempts per slot and $f=t-2y$, counting terminal recovery.

1. **Two circuits on one clock.** Take two disjoint copies of $K_{2,3}$,
   ten slots per epoch and one controller. Maximize the total
   $(63/50)y-f$. By the [partial alarm calculation](nodes/proofs/spare-side.md),
   the sum of the isolated optima is $67/128$. Test the narrower bracket
   $$
   \frac{4191}{8000}\ \le\ \sup_\pi\left(\frac{63}{50}y-f\right)
   \ \le\ \frac{131}{250}.
   $$
   The upper target grants both groups a redraw flag after each opener.
   For the lower target run the one-failure trigger in each group.
   Let each group see whether two predetermined tests in the other
   opener reproduce their old outcomes. Choose the two labels from
   known outcomes before the fresh bits arrive. Conditional on that
   choice a redraw is missed with probability $1/4$. Check the two
   policies jointly, including the case when both openings look
   unchanged. Recover the upper target when flags are supplied and
   the isolated value with separate independent redraw clocks.

   Can a third automatic retry in an all-resident opener improve
   the lower target? Enumerate both groups' tested and failed counts
   jointly. For a converse, charge a missed test against the information
   it could have supplied to the other group. Include idling and
   history-dependent decisions. A policy improving the lower target
   must give a strict limiting gap after all retries are counted.

2. **Two spares in one group.** Test $K_{2,4}$ at $b=3,9,10,17,18$.
   The fixed matching gives $y=1$. Three labels suffice for $11/8$
   and four for $13/8$. On $[1,11/8]$ compare the best
   [three-label policy](nodes/proofs/spare-frontier.md) with all
   four-label policies. Above $11/8$ try the line to full search,
   which tests until two exits work or all four are known. Certify
   its endpoint cost separately. A strict gain at $5/4$ or $3/2$
   would locate a rate where the policy needs revision. Price the
   decision to stop after the third distinct test, including returns
   to a previously working fourth exit. Compare against question 1
   to separate the effect of sharing a source from sharing a clock.

3. **A binding reservation.** Keep $K_{2,3}$, $b=3$, floor $5/4$
   and common integer report age $a$ with $ar\to\alpha$.
   The [held policy](nodes/proofs/spare-held.md) in the [matching model](nodes/proofs/matching-held.md) attains its lower
   bound through $\alpha=1/8$. Determine the largest such interval.
   Put $\beta=(1+e^{-\alpha})/2$. Using only reported-live relays
   gives at most $11\beta/8$ deliveries per slot in the limit.
   Thus for $\alpha>\log(11/9)$ some reported-dead selections are
   necessary, even though [capacity](nodes/proofs/aged-graph.md)
   exceeds the floor through $\alpha<\log(3/2)$.

   Test $\alpha=1/6,1/4,1/3$ using $a=\lceil\alpha/r\rceil$.
   Compare shorter reservations, early releases when a competing
   live report appears, and selections on dead reports. Track the
   time since last use of each relay. Prove upper and lower price
   bounds with explicit errors at these integer ages. Separate a
   failure of one rule from a strict gap for every admissible rule.

4. **Finite recovery.** On $K_{2,3}$ set $r=1/n$, $E=n^2$ and
   require the actual mean rate $5/4$ at both $b=9$ and $b=10$.
   The limiting difference in attempts per delivery is
   $107/35-1083/355=16/2485$. Give an explicit $N$ such that for
   every $n\ge N$ a legal ten-slot policy beats every nine-slot policy.
   Bound the transient loss before the first redraw and include the
   final drain in both counts. Adjust the initial policy mixture to
   hit the finite floor. Check the signs of both errors against
   [finite supporting prices](nodes/proofs/rate-frontier.md) on
   short histories. The case $r=c/E$ has a bounded expected number
   of redraws and remains a separate question in the archive.

5. **The unresolved interpolation.** Mix independent fair bits with
   weight $1-\theta$ and the [three-relay law](nodes/proofs/queue-rate.md)
   of weights $(1,5,5,5,5,5,5,1)/32$ with weight $\theta$.
   After two failures the third exit works with probability
   $(4+\theta)/(8-2\theta)$. The [posterior cutoff](nodes/proofs/spare-corr.md)
   rules out savings through rate one when $\theta\le4/(2b+1)$.
   Is the reverse strict inequality sufficient at floors $1/2$ and
   $1$? Test $b=2,3,5$ on both sides of the cutoff. A failed third
   probe creates a compulsory future test. Price it even when the
   first two exits later work. Use the six nonconstant masks as a
   control where the third exit after two failures is certain to work.

6. **Source guarantees.** Compare $K_{2,3}$ with neighborhoods
   $AB,BC$. The [relay sets](nodes/proofs/spare-circuits.md) agree.
   At $b=9,10$ require source floors $(3/4,1/2)$, then $(5/8,5/8)$.
   Both pairs total $5/4$. Test whether the aggregate minimum can
   still be achieved by choosing a covering assignment after each
   queue observation. Include the source identity of packets that
   remain in failed relays. Compare the attainable assignments with
   the [weighted matching bounds](nodes/proofs/matching-queue.md)
   and give a separating weight vector for any claimed strict loss.

7. **Fixed persistence.** Retain the original queue menu and take
   $p=1/2,17/20,63/64$ at feasible floors above $1/2$. Compare
   mixtures of the [one-lane policy](nodes/proofs/fixed-rate.md)
   and the cheapest delivery maximizer with the [finite error
   bounds](nodes/proofs/sharp-fixed.md). A third policy below their
   line must retain a certified gap as the horizon grows. Use the
   [short-history oracle](nodes/oracles/rate.md) for candidates.

## What the seventh cycle resolved

* **One spare.** The [complete price curve](nodes/proofs/spare-frontier.md)
  and [biased observations](nodes/proofs/spare-biased.md) give the global
  optimum at a limiting total floor on every one-spare graph with
  independent common-$s$ exits. The [graph reduction](nodes/proofs/spare-circuits.md)
  identifies the circuit of $d$ labels that can each be left out of
  a maximum matching. The line from the fixed matching to full search
  is optimal exactly through $b\le1+s^{-d}$. Beyond the break, the
  [calculator](scripts/experiments/spare_frontier.py) gives the
  thresholds and one initial mixing coin. On $K_{2,3}$ at $5/4$,
  the nine-slot price is $107/35$ and the ten-slot price is $1083/355$.
* **Observations from fixed lanes.** Each [fair fixed lane](nodes/proofs/spare-side.md)
  halves the probability that a redraw goes undetected by those lanes.
  One such lane improves the ten-slot circuit support in question 1
  by $63/416000$. With biased bits the value depends on the observed
  auxiliary mask.
* **Delayed reports.** At $b=3$ and floor $5/4$ the [price crossing](nodes/proofs/spare-held.md)
  is unique while both controllers are feasible in the interior.
  The held controller is cheaper below the root of
  $101e^\alpha+35\alpha=109$, approximately $0.057569$.
  The exact held price through $1/8$ and a lower bound beyond suffice
  for this comparison. The [simultaneous threshold](nodes/proofs/spare-joint.md)
  is about $0.074492$. On arbitrary graphs the [low-floor theorem](nodes/proofs/spare-plateau.md)
  gives the exact entire price curve in the common age and a finite
  threshold beyond which reports save no transmissions.
* **Correlation.** For two jointly matchable fair exits at floor $1/2$,
  [savings below three](nodes/proofs/spare-corr.md) occur exactly for
  $|\rho|>1/b$. Three exits can save even when every pair fails that
  test. The six nonconstant masks at $b=2$ cost $38/13$ at floor one.
  The simultaneous live-or-dead law has an exact two-segment cost curve.

## Archived priorities

The [previous shortlist](#cycle-seven-working-queue) and earlier queues
are preserved below. Items 4–7 from cycle seven remain open. Item 7
also appears in the active queue, and question 5 above carries the
unresolved part of that cycle's correlation test.

<details>
<summary>Seventh-cycle shortlist and earlier research queues</summary>

## Cycle seven working queue

The admission rule is unchanged. Add unification, blocker removal and falsifiability, then subtract redundancy. Admit at 11. The budget counts revisions to the abstraction.

| Rank | Question | Score | Track | Budget |
|---:|---|---|---|---:|
| 1 | On a complete graph with one spare relay, is there a sharp epoch length above which waiting breaks the straight cost boundary? | 5+5+5−1 = 14 | S1 | 3 |
| 2 | At what report age do queue observations become cheaper while both senders can still serve the required rate? | 5+5+4−1 = 13 | S1 | 3 |
| 3 | Which correlations within a redraw change the lowest cost on a graph, even when every exit works half the time? | 5+4+5−1 = 13 | S1 | 3 |

1. **Price a first-slot omission.** On a constant stretch let $h$ count failed residents and $l$ tested successes. Grant a redraw signal after slot one. For a support objective $\lambda y-f$, price a first test set of size $h+a$ by the *best* stopping rule after its iid outcomes, including zero additional probes. Charge at least $(\min(l,m)-a)_+/b$ in lost rate when the first matching is trimmed. Telescope a potential in $h$ across redraws and check every choice of $a$, including zero. Test $m=1,2,3$, biased bits and both sides of $b=1+s^{-(m+1)}$. At $m=2,s=1/2$, verify the two transition rows and the $1/224$ gap at ten slots. Beyond the first break allow several resident counts to trigger waiting. Require a rule with only observed queues that settles after any draw, including an undetectable one.

   For topology replace matchings by their covered relay sets. A rank-$m$ matroid on $m+1$ usable labels has one circuit plus forced labels. Compare the overlapping neighborhoods $AB,BC$ against $AB,C$ to test whether circuit size controls the threshold. Price independent summands at the same support slope and handle the common redraw clock explicitly.
2. **Compare at a feasible rate.** Fix $b=3$, $K_{2,3}$ and $y\ge5/4$. With $z=e^{-\alpha}$, the capacity check is $z>2/3$. The rejection-only premium $(1-z)/(1+z)$ meets $2/35$ at $z=33/37$. Price a switch by the retries since the last selection, conditioning on all reports up to the current dated mask. Test policies that retain old reported-live routes first, then fill vacancies. A strict extra charge at $33/37$ moves the crossing earlier. To infer uniqueness, compare support bounds at distinct ages, allowing idling, intermittent use and setups.
3. **Separate correlation from capacity.** At floors $1/2$ and $1$ retain the fixed matching baseline. For each untested omitted label compute the posterior from the observed tested outcomes. In the fair negatively correlated mixture, inspect the third exit after two successes and after two failures. Check whether savings from selectively skipping a low posterior survive unavoidable resident retries and first-slot omissions. Simultaneous live/dead draws give the opposite information ordering and capacity exactly $1$. Use direct conditional balances or a signed-price certificate to exclude cheaper alternatives.

## Cycle seven · What does a spare relay cost when sources compete?

Scores add unification, blocker removal and falsifiability, then
subtract redundancy. Every component ranges from 1 to 5. The admission
threshold is 11. The budget counts revisions to the abstraction.

| Rank | Question | Score | Track | Budget |
|---:|---|---|---|---:|
| 1 | On a complete graph with one spare relay, is there a sharp epoch length above which waiting breaks the straight cost boundary? | 5+5+5−1 = 14 | S1 | 3 |
| 2 | At what report age do queue observations become cheaper while both senders can still serve the required rate? | 5+5+4−1 = 13 | S1 | 3 |
| 3 | Which correlations within a redraw change the lowest cost on a graph, even when every exit works half the time? | 5+4+5−1 = 13 | S1 | 3 |
| 4 | With a finite expected number of redraws, which first-slot waits still save attempts? | 5+5+4−2 = 12 | S1 | 2 |
| 5 | How much can the held sender save by giving up one expected delivery from its maximum? | 5+4+5−2 = 12 | SD | 2 |
| 6 | Can a third report too old to affect optimal drops still reduce attempts per delivery? | 5+5+4−2 = 12 | S1 | 2 |
| 7 | At fixed persistence, does the limiting queue cost above half rate have a single linear segment in attempts per offer? | 5+4+4−2 = 11 | SD | 2 |

### Decisive tests

1. **The first theorem to try.** Use the [queue matching model](nodes/proofs/matching-queue.md)
   on $K_{m,m+1}$ with independent exit availability $s$, no setup,
   $b\ge2$ slots per epoch, $r\to0$ and $Er\to\infty$. Counts here
   are per slot across all sources. Write $y$ for deliveries, $t$ for
   attempts, $f=t-2y$ and $C=2+(1-s)/s$. The conjecture is that the
   straight line joining the cheapest full matching at $y=sm$ to
   full search is optimal throughout this interval exactly when
   $b\le 1+s^{-(m+1)}$. Test the conjecture against **every** causal
   matching, including empty and partial matchings.

   On $K_{2,3}$ with $s=1/2$ this predicts
   $t=3y+(2/7)(y-1)$ for $1\le y\le11/8$ through $b=9$.
   At $y=5/4$ the target ratio is $3+2/35$. At $b=10$ test the
   following deviation. Search for two successes, keeping every
   failed resident. On a settled epoch with one resident, leave one
   source idle in the first slot. Then use the exits just seen to
   work and resume the search until two work or all have been tried.

   The benchmark calculation is small. On a fresh mask, testing at
   most two labels initially and then searching gives settled failed
   counts $0,1,2,3$ with weights $(2,2,3,1)/8$. Testing three at
   once gives $(1,3,3,1)/8$. Full search uses the first row from
   count zero alone, giving $(y,f)=(11/8,83/56)$. The deviation
   also uses it from count one, predicting
   $(11/8-5/(16b),23/16)$. At ten slots this saves $1/224$ in $f$
   against the line. Certify the rows from queue observations
   without announcing redraws. For the converse try a potential
   indexed by failed residents and tested successes, allowing
   early stopping after every probe. Test the same argument on
   two sources with neighborhoods $\{A,B\}$ and $\{B,C\}$.

2. **Delay at a common feasible rate.** Keep $K_{2,3}$, $b=3$ and
   the floor $5/4$. Give the [held matching](nodes/proofs/matching-held.md)
   a common report age $a$ with $ar\to\alpha$. The
   [capacity calculation](nodes/proofs/aged-graph.md) gives
   $1+3e^{-\alpha}/8$, so compare costs inside
   $0<\alpha<\log(3/2)$. The lower premium
   $(1-e^{-\alpha})/(1+e^{-\alpha})$ reaches the proposed queue
   premium $2/35$ at $\log(37/33)$. Determine whether the actual
   crossing occurs earlier. Price residents left retrying after a
   route is abandoned. The [simultaneous comparison](nodes/proofs/joint-graph.md)
   already gives strict queue superiority for
   $\log(6/5)<\alpha<\log(3/2)$. Close the intervening interval
   and establish whether the price crossing is unique.

3. **Correlated failures.** On the same graph interpolate the
   independent fair law with the [three-relay law](nodes/proofs/queue-rate.md)
   of mask weights $(1,5,5,5,5,5,5,1)/32$. Also test a redraw
   making all exits simultaneously live or dead with equal chances.
   In the queue cost identity replace the probability of success
   on each untested label by its conditional value. Can deliberate
   omissions bias that correction enough to beat three attempts at
   a strictly positive floor? Test $1/2$ and $1$ per slot. Rule out
   changes explained solely by the maximum feasible matching size.

4. **Waiting through a finite run.** Return to the original three
   relays and $r=c/E$, but allow the local sender to decline one
   offer in place. Keep the held menu fixed. The [many-redraw
   calculation](nodes/hybrid/idle.md) predicts a different dividing
   floor from the [original price crossing](nodes/proofs/price-cross.md).
   Solve the time-dependent action inequalities for $c=1,10,100$ at
   floors $1/2,3/4,9/10$. Test whether the sets of resident counts
   triggering a first-slot wait shrink monotonically as time runs
   out, and whether each floor still has at most one crossing.

5. **Near maximum delivery.** For the [held sender](nodes/proofs/held-rate.md)
   at ages $(1,2,3)$, set the required mean count to
   $\max_\pi\mathbb E Y_\pi-\Delta$ for fixed
   $\Delta\in\{0,1/32,1/2,1\}$. Apply the [finite supporting
   prices](nodes/proofs/rate-frontier.md) at $c=1/8,1$. Determine
   the least constant slack that restores the interior optimum.
   Track how delaying fills on a dead stretch affects both future
   deliveries and the duration of retries. The [general region
   estimate](nodes/sea/rate-general.md) alone does not settle
   this boundary.

6. **An old third bit.** Keep the original held commands at ages
   $(1,1,d_E)$ with $r=c/E$ and $d_E/E\to\gamma$. At $c=1/8$
   compare $\gamma=1,32,\infty$ with no third report. The
   [drop comparison](nodes/proofs/slow-limit.md) loses the value
   of the third bit when $c\gamma\ge(16/3)\log(5/3)$ in this
   range of $c$. Test the price of a $3/4$ floor on both sides.
   Track occupancy at C after the fast pair recovers. Check the
   small-delay endpoint against the [age-two result](nodes/proofs/slow-short.md)
   separately for drops and attempts.

7. **Fixed copying probability.** With the original queue menu
   test $p=1/2,17/20,63/64$ at floors above $1/2$ inside the
   feasible range. Compare the [sharp bounds](nodes/proofs/sharp-fixed.md)
   with mixtures of the [one-lane policy](nodes/proofs/fixed-rate.md)
   and the cheapest delivery maximizer. A third schedule strictly
   below their chord with a certified endpoint bound refutes the
   two-policy description. Use [short history trees](nodes/oracles/rate.md)
   to find candidates, then require a strict gap surviving arbitrarily
   long horizons.

## What the sixth cycle resolved

* [An exact price oracle](nodes/proofs/rate-frontier.md) recovers optimal
  policies and initial coins for finite delivery floors.
  [One crossing](nodes/proofs/price-cross.md) becomes a critical
  fraction for rare redraws. [Genuine waiting](nodes/hybrid/idle.md)
  changes it. An [independent certificate](nodes/proofs/sharp-fixed.md)
  gives explicit finite errors.
* [Graph prices](nodes/proofs/matching-held.md), [weighted source
  rates](nodes/proofs/matching-queue.md) and [mixed-age
  throughput](nodes/proofs/aged-graph.md) imply [strict advantages
  on both metrics](nodes/proofs/joint-graph.md) at high enough ages.
* [A general limit](nodes/sea/rate-general.md) covers finite information
  states. [The third report](nodes/proofs/slow-short.md) can have
  an age-two discontinuity in a different scaling where only a
  bounded number of redraws is expected.

## Archived priorities

<details>
<summary>Sixth-cycle shortlist and earlier research queues</summary>

## Cycle six · Which policies buy the required delivery fraction at least pooled cost?

Score unification, blocker removal and falsifiability from 1 to 5, then
subtract redundancy on the same scale. Admit scores of at least 11.
The budget counts revisions to the proposed abstraction.

| Rank | Question and decisive test | Score | Track | Budget |
|---:|---|---|---|---:|
| 1 | At $1-p=c/E$, what is the least transmission cost per delivery subject to a positive mean delivery fraction? Test both classes at $c=0,1/8,1$ and floors $1/2,3/4,9/10$, including the cost of maximizing deliveries. | 5+5+5−1 = 14 | S1 | 3 |
| 2 | Which finite policies and initial mixing coin attain each floor? Compare the supported hull against a dual lower bound, including binding, slack and infeasible floors. | 5+5+5−1 = 14 | S1 | 2 |
| 3 | Which frozen policies attain the optimum, and when do attainable delivery and transmission pairs converge on other networks? Test a boundary floor and a graph with several recurrent classes. | 5+5+4−1 = 13 | S1 | 3 |
| 4 | How does one report delayed by a fixed fraction of the horizon change the crossing? Compare two fast bits and one slow bit with immediate and absent third reports. | 5+5+5−2 = 13 | S1 | 3 |
| 5 | Can a threshold separate fast from slow changes uniformly, or does a robust reversal survive? Require a certified interval or a strict counterexample away from an endpoint. | 5+4+5−2 = 12 | SD | 2 |
| 6 | How can the queue sender optimize a finite changing run without seeing redraws? Compare a legal history recursion with independent short policy trees, including cost ties. | 5+4+4−2 = 11 | S1 | 2 |

## Prior ranking · How many attempts buy a useful delivery rate?

Scores add unification, blocker removal and falsifiability, then subtract
redundancy. Each component ranges from 1 to 5. Admission starts at 11.
Budgets count revisions to the abstraction.

| Rank | Question | Score | Track | Budget |
|---:|---|---|---|---:|
| 1 | With $1-p=c/E$ and a positive delivery fraction required, what is the least pooled attempt cost in each class? Can the same policy also minimize drops? | 5+5+5−1 = 14 | S1 | 3 |
| 2 | If A and B report at age one but C takes a fixed fraction of the horizon, what is the limiting crossing? | 5+5+5−1 = 14 | S1 | 3 |
| 3 | Does a fourth relay preserve queue optimality, a unique crossing and the scale of that crossing? | 5+5+5−1 = 14 | S1 | 3 |
| 4 | At ages $(1,2,3)$ is there a second term in the scaled crossing, and is the approach eventually monotone? | 5+4+5−1 = 13 | S1 | 2 |
| 5 | Among all policies tied for minimum expected drops, what are the largest and smallest probabilities of beating recency on the same masks? | 5+4+5−1 = 13 | SD | 2 |
| 6 | Can a proof checker derive the limiting action inequalities directly from slot transitions and the dates of revealed bits? | 5+4+5−1 = 13 | S1 | 2 |
| 7 | If reports consume data slots, can an adaptive calendar retain the held advantage near the crossing? | 5+4+5−2 = 12 | SD | 2 |

### Decisive tests

1. **Attempts at a delivery floor.** Set $H=3E$ and require
   $\mathbb E Y\ge\rho H$ including final recovery. Count every failed
   exit attempt, even during setup. Begin with ages $(1,2,3)$,
   $\rho\in\{1/2,3/4,9/10\}$ and $c\in\{0,1/8,1\}$, checking
   feasibility before comparing ratios. At fixed $E$ expose the lower
   convex hull of $(\mathbb E Y,\mathbb E T)$ by minimizing
   $\mathbb E(T-\theta Y)$. Retain the attaining policies and the
   initial mixing coin at a binding floor. Compare the minimum ratio
   with the minimum among delivery maximizers. The
   [unconstrained bound](nodes/proofs/floor.md) is attained by a rule
   delivering one packet.

   Here are two attainable benchmarks at $c=0$, $H\ge6$. Test their
   optimality separately. The held sender uses A when it works, otherwise
   a live exit if one exists, and stays on A if all fail. The queue
   sender tries A, B, C until success, then stays. If all three fill,
   it switches every subsequent slot.

   | Frozen policy | $32\mathbb E Y$ | $32\mathbb E T$ |
   |---|---:|---:|
   | Held | $31H-14$ | $64H-29$ |
   | Queue | $31H-17$ | $85H-50$ |

   For the held counts, A works, only an alternative works, or the
   mask is dead with weights 16, 15 and 1. These branches deliver
   $H,H-1,1$ at costs $2H,2H-2,2H+1$. The queue branches with first
   success on A, B, C or none have weights 16, 10, 5 and 1. They
   deliver $H,H-1,H-2,3$ at costs $2H,3H-2,4H-6,3H$. At $c>0$ a
   resident created by one wrong choice can keep retrying for a
   positive fraction of the horizon. Retain the time each failed
   relay stays occupied when passing from the finite hull to a limit.

2. **Two fast bits, one slow bit.** Give A and B age one and C age
   $d=\lceil\gamma E\rceil$ with fixed $\gamma>0$. Test $1-p=c/E$.
   The [growing-age calculation](nodes/proofs/slow.md) handles a diverging
   second age but its short-window error need not vanish here. On the
   initial empty fast pair compute the probability that C is down
   from its latest complete report and all later fast bits. Update
   that probability as the delayed C stream reveals older changes.
   The decision to fill extra buffers can now affect several later
   redraws. Test $\gamma\in\{1/2,1,2\}$ against the age-one system and
   an otherwise identical system with no C reports. Establish which
   posterior and occupancy information an attaining policy must keep.

3. **Four parallel relays.** Give the empty and full masks weight 1
   and each of the other 14 masks weight 5. Keep three-slot holds,
   unit buffers, one setup loss and common age one. First compare the
   recency choice with every one-step deviation followed by recency,
   grouping histories by actual queue observations. A negative margin
   on a reachable history would refute optimality there. A global
   crossing claim still needs the optimized queue values. Test the
   [constant-mask potential](nodes/sea/lanes.md) against the exact
   conditional redraw rows before attempting a proof for more relays.

4. **A correction for finite horizons.** Write $c_E=E(1-p_E)$ and
   $c_*=\lim c_E$. Test convergence of $E(c_E-c_*)$ against the
   certified brackets at $E=200,400,800,1600$. Keep close pairs of
   redraws, monitoring flags and the final few traffic epochs in the
   first correction. At a tie in the leading action costs minimize
   the next coefficient over the tied actions. A proof of eventual
   monotonicity needs control of adjacent differences, since a
   remainder $o(1/E)$ alone can still oscillate.

5. **Optimizing the chance of winning.** Start at common age one and
   fix the queue priority A, B, C. At each held history retain every
   action attaining the expected-loss minimum. Inside that restricted
   tree propagate the conditional joint law of the recency state and
   cumulative loss difference. Optimize the probability of a strict
   held win in both directions, using only the reports available for
   each decision. Compute ties separately. Then test whether the
   extremal probabilities converge on the rare-redraw scale.

6. **From packets to a certified interval.** Have the checker generate
   the hidden queue tables, the report classes after each action and
   the current charges. Check one upper witness per class and all lower
   bounds over the remaining-time interval. Include zero-probability
   classes of the frozen law by cancelling their leading powers before
   division or by propagating unnormalized weights. The checker must
   reject a hidden-mask-dependent choice, a reinstated empty buffer
   on return to a blocked relay, and an omitted service during setup.

7. **Paid reports.** Compare fixed periodic reports with updates sent
   only on a change. Give the channel one binary use per occupied
   slot, charge its displaced offer and keep relay service active.
   Specify who observes silence and which reports survive collisions.
   Test whether a sender that learns the initial mask for free can
   afford subsequent updates at $1-p=c/E$. Then charge the initial
   transcript too. For both tests count only schedules that can
   actually deliver each decision by its stated deadline.

## What the fifth cycle resolved

* [Fixed ages](nodes/proofs/rare-general.md) give a limiting scaled crossing.
  For ages $(1,2,3)$ there is a [certified constant and rate](nodes/hybrid/bracket.md).
  [Direct finite brackets](nodes/oracles/rare.md) independently test the result.
* [Equal ages](nodes/proofs/equal.md) give a four-row model. Increasing
  delays reveal a [dependence on the initial route](nodes/proofs/growing.md)
  and a [threshold for filling buffers](nodes/proofs/slow.md) when one report is much older.
* [Loss fractions](nodes/proofs/rare-law.md) share a random limit.
  [Comparing the two policies on the same traces](nodes/proofs/stability.md)
  separates the chance of winning from expected delivery. A [constant
  price per redraw](nodes/direct/redraw-price.md) fails.

## Archived priorities

<details>
<summary>Fifth-cycle shortlist and earlier research queues</summary>

## Fifth cycle · Shortlist

Scores add unification, blocker removal and falsifiability, then subtract
redundancy. Each component ranges from 1 through 5. Budgets count
revisions to the abstraction. The first three tests address the same
threshold by different methods.

| Rank | Sharpening | Score | Track | Budget |
|---:|---|---|---|---:|
| 1 | Does the optimal delayed controller have a finite limiting control problem at $1-p=c/E$ for every fixed vector of positive ages? | 5+5+5−1 = 14 | S1 | 3 |
| 2 | Can an exact interval calculation isolate the limit of $E(1-p_E)$ at ages $(1,2,3)$ while allowing ties and changes of policy? | 5+5+5−1 = 14 | SD | 3 |
| 3 | Which states and actions matter on long constant runs, including free repositioning while every exit is dead? | 5+5+5−1 = 14 | S1 | 3 |
| 4 | Do both losses share a limiting dead-time fraction, and does knowing this fraction predict who wins after subtracting it? | 5+4+5−1 = 13 | S1 | 2 |
| 5 | At which expected delivery floors do the optimal pooled attempt costs change order, and can one policy attain both optima? | 5+4+5−1 = 13 | SD | 2 |
| 6 | Can a dated message mixing two epochs obstruct the causal simulation used to prove a unique crossing? | 5+4+5−2 = 12 | SD | 2 |

### Decisive tests

1. Subtract three drops per all-dead epoch. Separate the deterministic
   long-run choices from the transient caused by a new report. Bound
   both the cost and the probability of overlapping transients uniformly
   on a compact interval of $c$. Check that the limit retains the strict
   increase of the normalized gap.
2. Derive a small recursion over the constant runs for each controller.
   Bound the residuals of the proposed optimal actions over an entire
   interval and certify opposite signs at rational endpoints. Compare
   with exact finite Bellman values. Separate a numerical estimate from
   a root enclosure.
3. Force a single mask change and reveal each differing bit on its own
   date. Group the choices by the first change actually observed. Retain
   full bad queues after switching away, charge setup even on live
   destinations and allow repeated changes for free on a full dead mask.
   Test whether an isolated event price depends on the remaining time.
4. Use the same masks for both policies. Condition on the redraw count,
   include repeated draws of the same mask and find all endpoint atoms
   of the limiting dead fraction. Seek traces with the same fraction and
   opposite strict winners. Distinguish statements valid for every
   optimizer from statements using a particular tie convention.
5. Fix the recovery deadline. Intersect the lower convex hull of expected
   deliveries and attempts with the delivery floor. Include mixtures at
   a binding floor, rule out infeasible targets and compare with the
   best ratio among loss minimizers.
6. Try a binary XOR whose two dates straddle a backward simulation cut.
   A failed simulation leaves uniqueness open. Test optimal differences
   at three ordered rational persistences for alternating strict signs.

## Previous ranking · Does the scaled redraw threshold converge?

Scores add unification, blocker removal and falsifiability, then subtract
redundancy. Each component ranges from 1 to 5. Budgets count revisions
to the abstraction. The first three questions separate the asymptotic
location, the delivery objective and the observation graph.

| Rank | Question | Score | Track | Budget |
|---:|---|---|---|---:|
| 1 | For fixed report ages, does $E(1-p_E)$ converge, and can isolated redraws determine the limiting constant? | 5+5+5−1 = 14 | S1 | 3 |
| 2 | With a delivery floor, how does the minimum pooled attempts per delivery compare across the two causal classes? | 5+5+5−1 = 14 | S1 | 3 |
| 3 | Which encoders mixing sample dates, adaptive report schedules or current probes preserve a single crossing? | 5+5+5−1 = 14 | S1 | 3 |
| 4 | Can a proof checker derive the recency and refresh inequalities directly from causal packet transitions at every horizon? | 5+5+5−1 = 14 | S1 | 3 |
| 5 | Under $1-p=c/E$, does a common random fraction of dead time explain both large losses and an order-one ranking gap? | 5+4+5−1 = 13 | S1 | 2 |
| 6 | When a report, switch command and data attempt share a slot, which feasible reporting calendars actually move the crossing? | 5+4+5−1 = 13 | SD | 2 |
| 7 | Can one independently changed dwell, review interval or setup cost produce two strict sign reversals? | 5+4+5−2 = 12 | SD | 2 |

### Decisive tests

1. **Isolated redraws.** At ages $(1,2,3)$ the current estimates give
   $1/48\le\liminf E(1-p_E)\le\limsup E(1-p_E)\le5/23$.
   Subtract three losses per all-dead epoch before taking limits. For
   $r=c/E$ break traffic into blocks of $b=\lfloor E^{1/3}\rfloor$
   epochs. The expected number of blocks with two redraws is
   $O(b/E)$, so even charging three drops per affected
   epoch gives total $O(b^2/E)$. A redraw within a fixed number of
   epochs of a block boundary has probability $O(1/b)$ across all
   blocks. Prove a uniform bound on its excess cost before dropping
   these cases. For a single isolated redraw optimize the finite
   delayed-report transient with a continuation value on installed
   route, mask and full queues. A controller can reposition during
   an all-dead run, so independent identical per-redraw costs require
   proof. Compare the resulting scaled value recursion against exact
   finite Bellman values on rational $c$. Uniform convergence of the
   normalized difference on the root bracket and the strict increase
   in redraw odds would identify one limiting constant.

2. **The delivery frontier.** For $H=3E$ offers let $Y$ count deliveries
   including recovery and $T$ count all data attempts. Record the
   deadline and the recovery allowance separately. At fixed $p$ compute
   the attainable lower convex hull of $(\mathbb E Y,\mathbb E T)$ by
   minimizing $\mathbb E(T-\eta Y)$ in the causal trees. Keep an
   attaining policy for each exposed vertex. Intersect each edge with
   $\mathbb E Y\ge y$ and evaluate the ratio on endpoints, retaining the
   mixing weight of one initial private coin at a binding floor. A
   per-trace floor can exclude both component policies. First test
   $E=2,3$, $y/H\in\{1/2,3/4,9/10\}$, marking infeasible cases before
   comparing costs. The [unconstrained floor](nodes/proofs/floor.md) is now known for all $p$. The attaining policy delivers only one packet. A positive delivery fraction can remove that witness. Seek the first floor at which one controller's separate loss and cost rankings cannot be met by one policy.

3. **Report content.** The fixed calendar with one date per message
   now has an [exact visibility classification](nodes/proofs/visibility.md).
   A ternary symbol suffices, and a binary symbol cannot establish the
   crossing by itself. The next obstruction is one encoded bit mixing
   two dates on opposite sides of a backward simulation cut. Determine
   whether the weaker monitoring experiment can still be simulated
   causally. Test XOR of two delayed bits first. A current exit bit
   requires a new drift bound because it breaks blindness to redraws.
   Enumerate the binary maps of three current bits modulo label
   symmetry and include the information in delivery or silence when
   access is adaptive.

4. **End-to-end evidence.** Require the checker to reconstruct
   pre-service occupancy after an action, promote every tested lane
   including those served during setup, and partition histories using
   the next queue vector. Derive the six independent-redraw numerators (full, installed full in lexicographic order)
   $22,17,49,18,49,50$, the copy invariant and the recency continuation
   recurrence. Then check the passage from conditional flag margins to
   strict increase of the minimum over policies. Reject mutations that
   treat a full bad destination as empty after switching, suppress
   services during setup or choose a route using an unseen mask.
   Separate formula verification from the finite enumeration layer
   until both are linked.

5. **Concentration and tails.** Use the same masks for both controllers.
   Let $B=3\sum_t{\bf1}_{z_t=0}$ and let $N$ count internal redraws.
   For any policy $(B-L)_+\le3(1+N)$ by storage. The explicit delayed
   witness and the queue drift inequality give
   $\mathbb E(L^*-B)=O(1+c)$ at fixed ages and $r=c/E$.
   Thus $\mathbb E|L^*-B|=O(1+c)$ even for a horizon-dependent
   optimizer. The fraction $B/(3E)$ should converge to occupation
   time of the dead state under rate-$c$ Poisson redraws of a stationary
   mask on $[0,1]$. The event of no redraw already contributes masses
   approaching $e^{-c}/32$ at one and $31e^{-c}/32$ at zero. Compute
   the remaining atoms and continuous part, then test whether centered
   losses $L^*-B$ and their joint difference admit a limit independent
   of optimal tie choices. A mean crossing alone does not estimate the
   chance that one policy wins on a shared realization.

6. **Shared airtime.** Begin with a cut carrying one fixed binary use
   before two independent binary decisions. Count silence, timing and
   ACKs in the transcript alphabet if observable. Enumerate all
   compatible schedules and compare exact action feasibility with
   physical loss after charging the occupied slots to data. Replace a
   report stream by its minimal sufficient message for the frozen first
   decision and test whether the saved slot compensates for losing a
   later update. Any schedule whose transmissions depend on mask values
   must account for the information in their dates.

7. **Multiple changes of ordering.** A different strictly positive
   deterministic age vector alone cannot refute uniqueness in this
   model. Vary the review calendar independently of mask dwell, then
   vary one setup duration or one capacity, keeping the other features
   fixed. First search the one-epoch drift inequalities for a negative
   conditional redraw margin. If one exists, search the full optimal
   differences for three increasing rational arguments with signs
   $+,-,+$ or $-,+,-$. A failed sufficient inequality is only a lead.
   Certify all three signs by a realizing policy and lower bounds for
   every legal action under the same observation classes.

## What the fourth cycle resolved

* The [single-crossing proof](nodes/proofs/segments.md) covers every horizon with at least two epochs and every fixed vector of positive report ages. The [message test](nodes/proofs/visibility.md) determines when a reversal is possible with missing or compressed reports.
* [Queue optimality](nodes/proofs/queue-epochs.md) and [the finite summary for old reports](nodes/proofs/epoch-memory.md) explain what each policy must remember. The [three-metric theorem](nodes/proofs/efficiency.md) and [exact comparison](nodes/proofs/compare.md) distinguish a single useful program from unconstrained ratio minimization.
* [Long holds on any number of relays](nodes/sea/lanes.md) yield a uniform per-offer estimate. [Realized losses](nodes/proofs/tail.md) have a bound for irregular redraw dates. The exact mobile-network constants, competing use of airtime and larger data graphs remain open.

## Archived priorities

<details>
<summary>Earlier questions, experiments and scores</summary>

## Cycle four · Sharpening the first question

Scores add unification, blocker removal and falsifiability, then subtract
redundancy. Each component is in 1 through 5. Budgets count abstraction
revisions. These are ordered by the earliest decisive result.

| Rank | Sharpening | Score | Track | Budget |
|---:|---|---|---|---:|
| 1 | Does a blind choice at each redraw force a positive long-run gap, and must every optimal crossing lie within a constant times $1/E$ of full persistence? | 5+5+5−1 = 14 | S1 | 3 |
| 2 | Can conditioning on the number of redraws prove one crossing for all horizons even when the optimal causal policy changes? | 5+5+5−1 = 14 | S1 | 3 |
| 3 | Can the full held history and queue-only information sets be reduced enough to certify an adaptive optimum over an interval? | 5+5+5−1 = 14 | S1 | 3 |
| 4 | Which part of the result survives altered graph distances, a longer hold, or individual capacity changes? | 5+4+5−1 = 13 | S1 | 2 |
| 5 | Can two changes of ordering occur when reporting age, review calendar and mask dwell are varied independently? | 5+4+5−1 = 13 | SD | 2 |
| 6 | Which simultaneous reports cross a common bottleneck in time to remove a forced drop after accounting for displaced data? | 5+4+5−2 = 12 | SD | 2 |

### A stronger form of question 1

Can the same calculation bound the probability that a held policy ever catches up after a specified horizon? This scores 5+4+5−1 = 13 with a two-revision direct budget. Test an exponential of the compensated gap over every possible input to the redraw step.

### Decisive tests

1. Compare each controller to three drops per all-dead epoch. Charge
   the queue rule one unit of potential for an installed bad exit, even
   before that route carries a packet. Credit the held controller for
   available storage on a dead mask. Test every incoming queue and route
   under copy and redraw by a packet ledger. A delayed complete-mask
   witness gives the opposite bound. The [packet examples](anchors/epochs.md) fix the slot order.
2. Condition on $k$ redraws over all $E+2$ flags. Divide both losses by
   $p^{E+2}$ and use $x=(1-p)/p$. Positive coefficients for $k\ge1$
   prove monotonicity of the minimum of the held polynomials against
   the fixed queue rule. The unresolved step is bounding the slope of
   the advantage of an optimal queue policy over that rule, allowing
   the queue policy to change with $p$. A promising test compares a
   policy optimal at the left endpoint with the frozen-mask cost and
   its expected losses on the first two redraw layers.
3. A full mask, the next two A and B reports and the latest A report
   summarize the external information in a 64-way window. Carry the
   reconstructible queues after the fully reported epoch and the last
   two choices. A held switch into a previously full bad relay costs
   all three offers. Dropping that queue state fails on A, B, A with
   every exit bad. For the queue-only side, enumerate posterior classes
   after each candidate action, including exit services during setup.
   Check Bellman lower bounds on all legal actions, then a realizing
   policy on each interval.
4. The lower drift bound requires an action blind to the new mask and
   a three-slot hold. The opposite witness needs a finite delay for a
   complete mask. Test a single zero-delay path separately from longer
   positive delays. With a different review calendar keep the physical
   mask dwell fixed. Recompute the drift on the common period before
   comparing additional probe rights or larger queues.
5. Find three exact rational optimal signs in alternating order. Search
   near the boundary layer in $E(1-p)$, then outside it only after the
   schedule change invalidates the earlier bounds. Recheck each
   apparent reversal with exact causal action tables and rational
   interval certificates.
6. Give the cut just one fixed binary use before two independent binary
   decisions are due. Test whether all four joint decisions can be
   separated under common timing and silence conventions. Then count
   changes, lost first-hop offers, relay rejections and residents in the
   same replay. A missed deadline alone does not certify overflow.

## Prior ranking · Does the three-relay crossing persist over longer runs?

The [three-relay experiment](scripts/experiments/relay_hold.py) gives [a unique loss crossing](nodes/proofs/persistence.md) for two traffic epochs and three different report ages. A useful next theorem would say when its change in ordering survives a longer run, with the installed route and occupied buffers carried forward.

Scores add unification, blocker removal and falsifiability, then subtract redundancy. Each component ranges from 1 to 5. Admission starts at 11. The budget counts revisions to the abstraction. These are open investigations.

| Rank | Question | Score | Track | Budget |
|---:|---|---|---|---:|
| 1 | Does the optimal loss difference change sign exactly once for every horizon of three or more traffic epochs? | 5+5+5−1 = 14 | S1 | 3 |
| 2 | Can a Lean checker certify optimal causal policies over a whole persistence interval from packet transitions and polynomial bounds? | 5+5+5−1 = 14 | S1 | 3 |
| 3 | When reports and data compete for airtime, which control schedules can still reproduce the local decisions by their deadlines? | 5+5+5−1 = 14 | S1 | 3 |
| 4 | With a physical setup slot, how do report age, allowed change dates and a switch budget interact at first overflow? | 5+4+5−1 = 13 | S1 | 2 |
| 5 | How small a message lets a local forwarder override a held route and match a controller seeing both reports and current queues? | 5+4+5−1 = 13 | SD | 2 |
| 6 | What is the best pooled cost subject to a minimum delivery requirement and a limited recovery window? | 4+5+5−2 = 12 | SD | 2 |

### Decisive tests

1. **More epochs.** Keep the original mask law, unit buffers, three-slot holds, one lost offer per change and ages $(1,2,3)$ in epochs. Compare optimal held routing with optimal per-slot queue-only routing. Vary persistence $p$ over $[0,1]$, with no intermediate drain. For $E$ traffic epochs, each fixed queue-only policy has expected loss of degree at most $E-1$ in $p$. Including the three monitoring epochs raises the corresponding bound to $E+2$. At $E=3$ the local polynomial can already be quadratic, so endpoint checks alone need justification. **Three increasing rational values of $p$ with certified signs $+,-,+$ or $-,+,-$ for the optimal loss difference refute a single crossing.** Then vary one report distance or one capacity at a time. Keep the mask dwell fixed when testing changes to the review calendar.
2. **Check the optimization.** The [two-stage polynomial proof](nodes/proofs/polynomial.md) assumes given coefficient rows. Connect it to packet transitions and their induced observation classes, including changes to subsequent information caused by earlier commands. Check an attaining policy and a lower bound over every legal action, grouping indistinguishable histories before minimization. Use exact Bernstein coefficients on subintervals to check signs. Taking coefficientwise minima can give a lower bound without a realizing policy. The minimum of $p$ and $1-p$ at $1/2$ is $1/2$, although the coefficientwise minimum is zero. Reject a certificate that chooses a second action using an unreported mask bit or that silently omits a setup loss.
3. **Airtime.** Replace unlimited forwarding in the [control graph](nodes/proofs/control.md) by a shared channel on which a report hop, command, probe or data attempt occupies a slot. Start with two independent binary decisions due together. Both reports have individually timely paths through a common bottleneck with only one fixed binary transmission available. Two symbols cannot distinguish four required action pairs. Count silence and timing as symbols if allowed. Derive a joint feasibility condition, then use the [packet ledger](nodes/proofs/ledger.md) to test whether a failed deadline actually causes overflow.
4. **Paid calendars.** In the [two-port burst](nodes/proofs/locked.md), use capacity $K\ge1$, $T=K+1$, a known initial sign, flip probability $0<q\le1/2$ and free initial choice. A switch consumes one service slot and reveals no ACK. Otherwise attempt the installed port. With only attempted-port ACKs, let $m$ be the smaller of the pathwise budget and the maximum number of nonconsecutive allowed change dates in $2,\ldots,K-1$. Test the conjectured minimum drop probability
   $$q(1-q)^{K-1}\min\{1,2q/(1-q)\}^{m}.$$
   Only the all-miss branch matters. An isolated change followed by an attempt replaces two stay misses of probability $(1-q)^2$ by an odd number of flips over two transitions, of probability $2q(1-q)$. Try adjacent changes and a final-slot change first. Then deliver a delayed state sample during setup. Seek the shortest schedule where equal $m$ gives unequal optima because of that information.
5. **Local overrides.** For one override, group remote histories by the message sent. At each possible local queue reading, a group must share an optimal action across all compatible histories of positive mass. Can the minimum alphabet be certified by the smallest partition with this property? Pairwise agreement alone fails for optimal sets $\{A,B\},\{B,C\},\{A,C\}$. Extend to two overrides with retained memory and charge the same physical changes to both controllers. Check which queue histories are reachable under the installed program.
6. **Useful delivery.** A slot-by-slot policy can spend five of six offers changing routes to optimize attempts per delivery. Impose $\mathbb E Y\ge y>0$ by a fixed deadline, charge retries and record residents separately. Test whether two deterministic policies mixed by one initial private coin always suffice at a binding expected floor. Compare with a per-trace floor, which can exclude either component. Recompute pooled cost from total attempts and deliveries for the mixture.

## What the third cycle resolved

- [Directed propagation](nodes/sea/telemetry.md) and [exact history value](nodes/sea/decisions.md) extend the earlier information result beyond a common reporting delay.
- [Prediction at use time](nodes/sea/forecast.md), [finite loss](nodes/proofs/locked.md) and [optimal remote histories](nodes/oracles/burst.md) separate information, waiting and mandatory holds.
- [Path regret](nodes/proofs/posterior.md), [delayed exit reports](nodes/proofs/probe.md) and the [age counterexample](nodes/oracles/younger.md) settle the questions about detours, joint shocks and age alone. The ACK result covers a committed prefix. Fully sequential exit probes are still open.
- [Reconfiguration prices](nodes/proofs/review.md), [installation downtime](nodes/proofs/disruption.md) and [the three-relay thresholds](nodes/proofs/persistence.md) address changing paths and give distinct tests for the two metrics.

## Third-cycle questions and scores

<details>
<summary>Completed investigations and the hold-time extension</summary>

A remote node can optimize over every path and exploit the known
interference law. The question is what it can infer before its decisions
take effect. The next tests extend earlier items 1, 4 and 6 and the
[observation comparison](nodes/sea/information.md) to unequal timestamps.
The priorities below use the same four-component rubric.

| Test | Score | Route | Budget |
|---|---|---|---:|
| Timestamped telemetry, control distances and the last usable sample | 5+5+5−1 = 14 | S1 | 3 |
| Finite observation classes, universal routing cost and strict value of local information | 5+5+5−1 = 14 | S1 | 3 |
| Exact hidden-state prediction error at each age, including fresh correlated measurements | 5+5+5−1 = 14 | S1 | 3 |
| Transfer the error floor to finite drops and attempts on a congested cut | 5+5+5−1 = 14 | S1 | 3 |
| Optimal packet decisions and exact state enumeration against a local ACK rule | 5+5+4−1 = 13 | SD | 2 |
| Posterior path prices, delayed edge use and geometry of competing paths | 5+4+5−1 = 13 | SD + S1 | 2 |
| How much can a few returning acknowledgments reveal under joint shocks? | 5+4+5−1 = 13 | SD | 2 |
| Attack scalar age rules, hidden-state leakage and universal dominance claims | 5+4+5−1 = 13 | S3 | 2 |
| Can one hidden most recent transition force strict overflow even below the mean-error threshold? Compare every policy on the full tree at capacities near the horizon. | 5+5+5−1 = 14 | S1 | 3 |
| Separate a fixed next hop from an installed local program. Test a forced hold and a one-slot service blackout. | 5+5+5−1 = 14 | S1 | 3 |
| Compute when a switch is worthwhile with unequal future review ages. | 5+5+5−1 = 14 | S1 | 3 |
| Certify the reversal across all persistence values and distinguish pooled optima from a common witness. | 5+5+5−1 = 14 | SD + S1 | 3 |

</details>

## Previous research queues

The rankings below are preserved as history. The six items above form the current queue. In particular the earlier question about equal marginal probabilities has a negative answer for the committed-prefix problem. Unresolved questions about admission planners, delays and traffic priorities remain available.

<details>
<summary>Earlier questions, experiments and scores</summary>

**How much useful transmission time is enough to keep the advantage?**
On a line, the delivery gap is unbounded with a full recovery period,
yet it vanishes in the short-window controls. On arbitrary graphs the
[retry correction](nodes/proofs/residual.md) measures how much reachable
space a fast burst left unused. The next step is to predict this term
before observing the endpoint.

## Ranked next experiments

Score adds unification, blocker removal and falsifiability, then subtracts
redundancy. Each ranges from 1 to 5. The admission threshold is 11.
Budget counts allowed revisions to the abstraction. All seven items below
are open. No checked result has a pending proof obligation.

| Rank | Test and starting point | Score | Next route | Budget |
|---:|---|---|---|---:|
| 1 | Derive a service or deadline bound for early refusals. Compare two outages on a shared channel, carrying residents, deadlines and link estimates. Charge probes and retries. [H11–H12, H16, H21, H23–H24](HOOKS.md) | 5+5+5−1 = 14 | S1 | 3 |
| 2 | Can the best source order chosen in advance always guarantee a fraction $1/2+\epsilon$ of the adaptive optimum for some fixed $\epsilon>0$? [Fixed order](nodes/proofs/fixed-order.md) | 5+5+4−1 = 13 | SD + S1 | 2 each |
| 3 | Prove that the [flow planner](nodes/direct/flow.md) selects a safe source without enumerating tight groups. Connect a verified residual-network certificate to the admission theorem. | 5+4+5−1 = 13 | S1 | 2 |
| 4 | Replace a certified live relay with actual ACK observations. Do equal marginal outage probabilities still give equal optimal losses? [Multiple relays](nodes/proofs/many-relays.md) | 5+4+4−1 = 12 | SD | 2 |
| 5 | Bound priority loss when future demand is unknown, and distinguish admitted value from delivered value under FIFO and LIFO. [Finite priorities](nodes/proofs/priority.md) | 5+4+4−1 = 12 | SD | 2 |
| 6 | Do disjoint simultaneous transfers preserve the serial bounds under stale reports with a margin for estimation error? [Interruptions](nodes/proofs/interruptions.md) | 4+4+5−2 = 11 | S1 | 3 |
| 7 | What is the optimal delayed pooled cost for each asymmetric two-relay prior? [Earlier lower bound](nodes/proofs/pooled.md) | 4+4+5−2 = 11 | SD | 2 |

### What could overturn a candidate result?

1. Change only the live-frame budget on the [line](nodes/hybrid/path-checks.md)
   and [diamond](nodes/hybrid/network.md). Compare cumulative departures
   with current-batch IDs. Try to reverse delivery and attempt rankings
   independently. Compare local-only readiness on the delayed fork with
   downstream progress. A full source can have no legal outgoing move
   while its receiver still has work.
2. On [incidence graphs](nodes/proofs/hall.md) minimize over relaxation
   outcomes for each word, then maximize over words. A family approaching
   half even after that maximization defeats any uniform improvement.
   The [triangle](nodes/friction/fixed.md) only rules out a guarantee of one.
3. Search for an unmarked source whose residual neighborhood reaches a
   tight group excluding it. Replay any witness using [the subset planner](nodes/direct/plan.md).
   The Python search already scales beyond subset enumeration. The open
   task is to prove its algorithmic refinement in Lean.
4. Pair correlated laws with identical marginals on three or four relays.
   Enumerate causal policies after each ACK. Compare losses and pooled
   cost after the first try to identify the value of the next bit.
5. Give two sources access to just one shared slot. Hide a later
   high-value request until a low-value one is admitted. Test priorities
   with and without packet replacement.
6. On the fork and cycle, seek a guarded move that violates the pressure
   condition on current queues or a permanent stall after reports refresh.
7. Enumerate the first-cycle candidate policies below. A better interior
   mixture than both endpoints would refute the cost conjecture.

## What the second cycle resolved

The [graph guide](causeways/graphs.md) covers exact saturation, gated
recovery, topology, optimal admission, fixed-order and early refusal
bounds. The [two-run law](nodes/proofs/programs.md) handles arbitrary
saturated programs with fixed internal constraints. The [ledger](nodes/proofs/ledger.md)
accounts for detours and the [line](nodes/proofs/line.md) separates
both metrics. The [planner](nodes/direct/flow.md) implements the
subset calculation with a grouped flow. The Lean results stop at the
mathematical admission and selection statements.

Complete recovery with a fixed pressure gate is settled at the level
of queue counts. Active estimator evolution and bounded airtime remain
open. The [new relay thresholds](nodes/proofs/many-relays.md) settle when
strict improvement is inevitable in that model. The exact best delayed
cost for every asymmetric instance is a more detailed question.

## Earlier candidate tests and scores

The following first-cycle entries are retained as the original research
record. Rows 1–4 now feed the service, observation and stale-report
questions above. Row 5 remains a separate refinement at its original
score.

| Rank | Question | Score | Route | Budget |
|---:|---|---|---|---:|
| 1 | Do both gains persist under the actual recovery rule? | 5+5+5−1 = 14 | S1 | 3 |
| 2 | For how many assignments are the two outages indistinguishable? | 5+5+4−1 = 13 | SD | 2 |
| 3 | What changes when service, probes and retries compete for airtime? | 5+5+4−1 = 13 | S1 | 3 |
| 4 | Which modeled decisions match the packet-level implementations? | 5+5+3−1 = 12 | SD | 2 |
| 5 | What is the optimal pooled cost with asymmetric priors and delayed feedback? | 4+4+5−2 = 11 | S1 | 2 |

### Original tests for those five questions

1. **Recovery.** Compose two outages using [H1 and H7–H8](HOOKS.md).
   Preserve data, virtual backlog and estimator state between episodes.
   Compare ACK-only updates, paid probes and explicit gate release. Seek
   the shortest reversal or a drain bound under a stated activation rule.
   Start just above and below the [two-packet threshold](nodes/hybrid/recovery.md).
2. **Effective delay.** Couple the two [outage worlds](nodes/proofs/feedback.md)
   with identical private randomness. Record the first decision where an
   ACK, congestion bit, overheard packet, beacon or local estimator
   distinguishes them. Count earlier assignments and compare with $K$
   and $2K$. Switch margin and a half-full flag require separate tests.
3. **Airtime.** Introduce one shared transmission opportunity, a per-packet
   retry limit and charged probes one at a time. Use [H2](HOOKS.md) on a
   common service trace. Once schedules diverge, seek a new bound or
   minimal reversal. Record retry discard separately from buffer overflow.
4. **Protocol fidelity.** Replay matched channel opportunities and
   arrivals against versioned implementations. Log the first departure
   from a modeled transition. Toggle that mechanism alone. Compare
   ACK timing, receiver admission, LIFO eviction, real and virtual queues,
   null traffic, retries, estimator updates, loop repair and beacons.
   See the [field hypothesis](nodes/friction/attribution.md).
5. **Asymmetric cost.** Extend [fully blind costs](nodes/proofs/pooled.md)
   to [partial feedback](nodes/proofs/feedback.md). For $1\le m\le n$,
   let $r=n-m$, $a=(m-K)^+$ and $h=\min(K,a)$. Let $y$ be the number
   of assignments to the second distinct relay in the initial $m$, capped
   at $h$. Candidate lower bounds are

$$\mathbb E D\ge p(a-y),\qquad
\mathbb E F\ge pn+(1-p)\left(y+r\mathbf 1_{y>0}\right).$$

A candidate sends $m-y$ to A, then $y$ to B, then uses the working
relay. If B is blocked, the first assignment to B starts retries
throughout the revealed suffix. Check the two endpoint plans $y=0,h$
by enumeration, then try to prove that the smaller pooled cost is
optimal even with private randomization. This is a conjecture.

### First-cycle paired test design for questions 2–4

Freeze two predictions from the [archive](scripts/experiments/network-results.json)
before collecting held-out data. At block size one and zero report age
pressure wins both comparisons on complementary links. On strong A it
loses fewer packets but spends more per delivery. Use fresh exogenous
traces, common arrival and link-by-time draws including unused links, and
balanced initial tie choices. A pilot could start with 30 independent
trace pairs per profile. Randomize execution order on hardware.

For each unique packet count generation, admission, rejection or eviction,
ACKs, retry exhaustion, observed reports, decisions, control traffic,
sink delivery and final residence. Reconcile generated packets with
deliveries, disjoint losses and residents. Prespecify a measurement
window and a separate recovery window. Use ratios of pooled counts.
Resample whole trace pairs to form simultaneous intervals for pressure
minus tree on drops per offer and attempts per unique delivery. Both upper
limits must be below zero to support both improvements. A wholly positive
interval contradicts that predicted gain. A zero-crossing interval is
inconclusive. Cost is undefined when there are no deliveries.

## Completed work

The [five examples](anchors/ANCHORS.md) seeded the following portfolio.
The scores below are those at entry. The next cycle keeps each result
as a regression test.

| Selected question | Score | Initial budget | Result |
|---|---:|---:|---|
| Stale assignment and fresh occupancy | 14 | 2 | [Two relays](nodes/sea/relays.md) |
| Failure prefix and final admission | 13 | 2 | [Sharp bypass threshold](nodes/direct/first-hit.md) |
| Withholding and admission | 12 | 2 | [One queue](nodes/proofs/one-queue.md) |
| Matched simulation with reports of different ages | 11 | 2 | [Diamond network](nodes/hybrid/network.md) |
| Shared decisions before later feedback | 14 | 3 | [Delay floor](nodes/proofs/feedback.md) |
| Differential forwarding in tandem buffers | 14 | 2 | [Usable storage](nodes/proofs/storage.md) |
| Markov switching after lost ACKs | 14 | 2 | [Capacity two](nodes/proofs/flips.md) |
| Response time with local updates and a margin | 13 | 2 | [Estimator](nodes/hybrid/estimator.md) |
| History under independent fair interference | 14 | 2 | [Equal laws](nodes/sea/information.md) |
| Arbitrary capacities and Markov flips | 13 | 2 | [Complete ordering](nodes/proofs/general-order.md) |
| Held packets and recovery probes | 13 | 2 | [Recovery](nodes/hybrid/recovery.md) |

## Cycle 2 admissions for graph generalization

For this cycle, the main question is which routing bounds hold independently of topology or policy. Scores add unification, blocker removal and falsifiability, then subtract redundancy. Each component is 1 to 5. The admission threshold is 11.

| Candidate | Score | Route | Budget |
|---|---|---|---:|
| Saturation, recovery and repeated service on any finite directed graph | 5+5+5−1 = 14 | S1 | 3 |
| Delayed choices with arbitrary correlated outages and heterogeneous capacities | 5+5+5−1 = 14 | S1 | 3 |
| A family with an unbounded gap on both metrics | 5+4+5−1 = 13 | SD | 2 |
| Remove the time separation and admission guarantees | 4+5+5−1 = 13 | SD | 2 |
| Work accounting with cycles, detours and arbitrary graph distances | 5+4+5−2 = 12 | S1 | 2 |

Keep the original models and the complete drain as special benchmarks. Separate a capacity guard at the receiver from sending into a full relay and losing the packet after an acknowledgment.

### Graph consequences selected after the saturation proof

| Candidate | Score | Route | Budget |
|---|---|---|---:|
| Recover every stable input from two extremal probes, even for an arbitrary sequence of sources and exit sets | 5+5+5−1 = 14 | S1 | 2 |
| Express service in terms of shortest distances, including the marginal value of another slot per node | 5+5+5−1 = 14 | S1 | 3 |
| Determine whether a single added slot can unblock an unbounded amount of service and prove monotonicity | 5+4+5−1 = 13 | SD | 2 |

### Multi-source extension after the endpoint theorem

| Candidate | Score | Route | Budget |
|---|---|---|---:|
| Every subset of sources obeys a common saturation bound. Test submodularity and greedy priority schedules. | 5+5+5−1 = 14 | S1 | 3 |
| Generalize the original BCP gradient example to arbitrary timed offers and temporary service restrictions | 5+5+5−1 = 14 | S1 | 2 |
| Exact feasible integer demands under adversarial transfer order, with adaptive selection of the next source | 5+5+5−1 = 14 | S1 | 3 |
| Minimum rejected demand over all source choices, via maximum excess over a subset rank | 5+5+5−1 = 14 | S1 | 2 |
| Test expressiveness on bipartite graphs. Can one neighbor set per source realize any coverage rank after accounting for one local slot? | 5+4+5−1 = 13 | S1 | 2 |
| Construct an executable certificate, including an adaptive order and an overloaded subset for a user-supplied graph | 5+4+5−1 = 13 | SD | 2 |

### Further consequences of the admission theorem

| Candidate | Score | Route | Budget |
|---|---|---|---:|
| Sharp guarantee without control of request order, and its failure without settlement | 5+5+5−1 = 14 | SD | 2 |
| Recover a quantitative bound for early refusals via residual reachable space | 5+4+5−1 = 13 | S1 | 2 |
| One feasible finite selection optimal at every priority threshold | 5+4+5−1 = 13 | SD | 2 |
| Replace subset enumeration with a grouped flow network and residual search | 5+5+5−1 = 14 | SD | 2 |

</details>

</details>

</details>

</details>

</details>

</details>

</details>

</details>

</details>

</details>

</details>
