---
id: "oracle-tree-literature"
title: "What CTP, BCP and quickest detection already establish"
state: "S3"
track: "oracle"
status: "partial"
branch_budget_remaining: null
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["sea-tree-model", "oracle-age-literature"]
enables: ["proof-tree-detect", "proof-tree-lag", "oracle-tree-sweep", "proof-tree-fix", "proof-tree-cross", "proof-tree-silence", "proof-tree-depth", "proof-tree-rate", "causeway-tree", "oracle-tree-audit"]
refuted_by: []
artifacts: {"lean": [], "python": []}
extension_hooks: []
---

# What CTP, BCP and quickest detection already establish

**A local failure can be visible long before the next beacon.** On Tutornet, node 53 of a collection tree changed parent after twelve failed transmissions in 325 ms, while the beacon rate had fallen to one per eight minutes. The distinction matters for [Target 3](../../TARGETS.md). A tree controller learns about the link it uses from its own acknowledgements (ACKs). It learns about the route beyond that link from neighbours. A local queue sender hears its own ACKs too, but the information it needs from neighbours concerns their backlogs. A remote controller given delayed observations of every link solves a different inference problem.

## TREE · From the metric to the implementation

[De Couto, Aguayo, Bicket and Morris, MobiCom 2003, §3.1, equation (1)](https://courses.csail.mit.edu/6.885/spring06/papers/DecoutoABM.pdf#page=4) assign a link the expected transmission count $1/(d_f d_r)$ and sum along the route. Their implementation measures reception in each direction with jittered broadcast probes about once per second over ten seconds. Figure 4(a) and the accompanying text report that at 1 mW, 28 of the 124 pairs with some reception differed by at least 25% between directions. Using an inbound beacon as a proxy for outbound success therefore needs a reciprocity assumption. A missing ACK can also mean that the receiver got the data but its reply was lost.

For independent attempts of fixed joint success probability $p>0$ and a cap $R$, our single-hop check gives success probability $1-(1-p)^R$ and mean attempts per offered packet $[1-(1-p)^R]/p$ by summing the survival probabilities. The ratio is still $1/p$. A multihop price with downstream drops, time-varying links or control traffic needs separate accounting.

[Fonseca, Gnawali, Jamieson and Levis, HotNets 2007, §§3.1–3.3 and Figure 5](https://geometry.stanford.edu/lgl_2024/papers/fgjl-fbwle-07/fgjl-fbwle-07.pdf) combine physical quality, ACK, pin and compare bits. The unicast sample is $k_u/a$ for $a>0$ acknowledgements and a failure count since success otherwise. A beacon estimate smooths reception before inversion. A second exponentially weighted moving average combines the two streams. Figure 5 illustrates $k_u=5,k_b=2$. On Mirage, §4 and Figure 6 report 31% lower cost after introducing unidirectional estimation together with ACK feedback. That intervention changed two mechanisms. It cannot isolate the value of a faster ACK window.

[Gnawali et al., SenSys 2009, §§4.1–4.3 and 5](https://www2.cs.uh.edu/~gnawali/papers/ctpsensys2009.pdf#page=4) describe CTP Noe. The [journal article, 2013, author manuscript, §4.3, Figure 6, §§5.2–5.5 and 6](https://www2.cs.uh.edu/~gnawali/papers/ctptosn2014.pdf#page=12) specifies five unicast samples and illustrates two beacons. Both accounts describe an improvement of at least 1.5 ETX, beacon intervals doubling from 64 ms to one hour, and up to 32 retransmissions. A pull request from a node lacking a route, a substantial cost decrease or an inconsistent cost gradient prompts a reset. The journal article also describes beacon suppression.

### Source check at TinyOS revision a59dd13d

The [TestNetwork build](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/apps/tests/TestNetwork/Makefile#L3-L6) selects the four-bit estimator. [TEP 123 §6.1](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/doc/txt/tep123.txt#L234-L268) names that component but describes ETX 6 after five failures and a reset on a cost increase of at least one. The following checks use the executable branches of this revision. The separate [le estimator](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/le/LinkEstimatorP.nc#L259-L287) uses extra ETX and different rounding.

| Decision | Behaviour in the selected source | Code |
|---|---|---|
| Update on data | Store ETX in tenths. At $n\ge5$ attempts and $s>0$ successes, set $z=\lfloor10n/s\rfloor$ and clear both counts. At $s=0$ use $z=10n$ and **retain** both counts. Each subsequent failure gives another update. In either case $e\gets\lfloor(9e+z)/10\rfloor$, so the new weight is $0.1$. | [Constants](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/4bitle/LinkEstimatorP.nc#L65-L91), [arithmetic](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/4bitle/LinkEstimatorP.nc#L280-L303), [ACK and no-ACK callbacks](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/4bitle/LinkEstimatorP.nc#L509-L553) |
| Update on beacons | A received sequence number exposes gaps. The threshold is three sequence positions including inferred losses. A gap above ten reinitializes the entry. Inbound quality is scaled to 250, smoothed after initialization and inverted before the ETX blend. | [Sequence processing](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/4bitle/LinkEstimatorP.nc#L306-L387) |
| Select a parent | Add the link and advertised costs. For an eligible alternative and a valid uncongested incumbent, require $e_{\rm alt}+15<e_{\rm current}$. Equality keeps the parent. Check the alternative link against 50 tenths. A switch clears the selected neighbour's data counters. | [Thresholds](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/TreeRouting.h#L4-L10), [link filter](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpRoutingEngineP.nc#L260-L263), [comparison and reset](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpRoutingEngineP.nc#L290-L365) |
| Advertise and recompute | The interval ranges from 128 to 512000 binary millisecond ticks (nominally 125 ms to 500 s). Pick a transmission offset in the second half, then double up to the cap. A separate 8192-tick timer requests route computation. The beacon timer posts a send task with no consistency-count test there. | [Wiring](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpP.nc#L137-L163), [units](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/doc/txt/tep102.txt#L75-L78), [intervals](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpRoutingEngineP.nc#L174-L211), [startup](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpRoutingEngineP.nc#L226-L234), [callbacks](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpRoutingEngineP.nc#L437-L455) |
| Reset | On switching parent the ordinary improvement test for a reset is **strictly above 20 tenths**. Pulls and a forwarded packet with previous cost at most the local cost can also reset the interval. A symmetric reset on either sign of a relay's change is an experiment. | [Switch](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpRoutingEngineP.nc#L343-L365), [pull](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpRoutingEngineP.nc#L502-L509), [snooping](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpForwardingEngineP.nc#L733-L740), [loop](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpForwardingEngineP.nc#L615-L630), [reset handlers](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpRoutingEngineP.nc#L557-L568) |
| Retry | An ACK-enabled queue entry starts at 30. A completed send missing its ACK updates the estimator, requests route recomputation and decrements **before** testing. The thirtieth such failure drops the packet. An error sending at the radio takes a different branch. | [Cap](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpForwardingEngine.h#L82-L91), [local](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpForwardingEngineP.nc#L310-L318) and [forwarded](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpForwardingEngineP.nc#L609-L614) entries, [send completion](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpForwardingEngineP.nc#L527-L568) |

For an audit trace, start at $e=10$ with empty counters and no beacons. Failures one through four leave $e$ unchanged. Failures five through eight use samples $50,60,70,80$ and yield $14,18,23,28$. A competitor at 12 first clears the margin after failure eight, so attempt nine uses the alternative. The [cycle-one trace](../hybrid/estimator.md) uses a sample of 50 on **every** failure and an inclusive margin. It switches after failure six. Neither trace predicts a specific mote's initial counters, route alternatives or time between retries. The source's [eight-bit counters](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/4bitle/LinkEstimator.h#L114-L118) also limit literal extrapolation of an unbounded failure run.

## LAG · Attempt, advertisement and report times

[Levis, Patel, Culler and Shenker, NSDI 2004, Figures 7 and 12](https://www.cs.cmu.edu/~dga/15-849/papers/trickle-nsdi2004.pdf) give the Trickle precedent. Listen in the first half, choose a time in the second, transmit if fewer than $k$ matching summaries arrived, double on expiry and restart at the minimum on new information. In §5.3, Figure 16, the 19-mote office deployment had 14 instrumented motes. Average time to reprogram the monitored set was just over 22 s for a 60 s upper interval and 32 s for a 20 min upper interval. The endpoint was code installation. A delivery bound for a route advertisement still needs a reception law, reset history and hop order.

The [SenSys agility experiment, §6.8](https://www2.cs.uh.edu/~gnawali/papers/ctpsensys2009.pdf#page=10) behind the opening observation stopped data for 14 minutes, removed parent 26 and restarted node 53, which chose node 40. Local attempts let a node switch using cached alternatives. The result challenges any model requiring a fresh beacon *before* it can leave a failing parent. It gives no time bound for another node to learn the new route. In §6.6, Figure 6, the authors count 12,299 beacons, 4,485 due to parent changes and 3,025 inconsistencies over 6.5 hours. The residual ratio $(12299-4485)/3025\simeq2.58$ is an **upper bound** on beacons per inconsistency because ordinary and pull traffic remain.

There is a direct precedent for the remote controller comparison. [Murugesan, Schniter and Shroff, 2012, §II and Proposition 5, equations (25)–(27)](https://phil-schniter.web.app/pdf/tit12_sched.pdf#page=10) prove equality of optimal sum throughput for two independently evolving, statistically identical ON/OFF Markov channels under delayed feedback from the chosen user and equally delayed feedback about both users. They assume saturated traffic and a feedback delay common to both reports in the enhanced system. In their model an ACK or NACK reveals the attempted channel state. A noisy ACK on a lossy link, an unused link sampled by an incoming beacon and a downstream cost are three different observations. Their equality does not bound the performance of a specified smoothed rule between two [report-only optima](../proofs/age-payoff.md).

## DETECT · What the comparator optimizes

**The reflected recursion has direct precedents.** [Stadje, 1987, abstract](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/asymptotic-behaviour-of-a-stopping-time-related-to-cumulative-sum-procedures-and-singleserver-queues/E493BEAB15C281EDC33C2F08760B227D) explicitly connects one-sided cumulative sums and single-server queues. [Lucrezia, Sacerdote and Zucca, 2025, equation (1) and following discussion](https://www.mdpi.com/2227-7390/13/7/1166) write the Lindley recursion and discuss both uses. Their distributional calculations concern Laplace jumps. For the Bernoulli case the upper statistic and reference value in [Fatemi Ghomi and Sogandi, 2019, equations (3)–(4)](https://link.springer.com/article/10.1007/s40092-018-0290-6) already give the following calibration.

Let $X_t$ indicate successful service and let success fall from $p_0$ to $p_1$, with $0<p_1<p_0<1$. Put $u=\log((1-p_1)/(1-p_0))$ and $v=\log(p_0/p_1)$. A failure contributes $u$ to the log likelihood ratio, a success $-v$. Starting at zero, the cumulative sum (CUSUM) divided by $u+v$ satisfies

$$
Q_t=\max\{0,Q_{t-1}+u/(u+v)-X_t\}.
$$

This is the upper statistic for **failures** $1-X_t$ with reference value $v/(u+v)$. A fluid queue with that constant input $u/(u+v)$ before service and an observed potential service bit each step has this path exactly. Packet arrivals, an unobserved idle slot, a cap drop or a competing backlog can break the identification. A queue sender switching on a delayed difference of two occupancies needs an additional argument.

* **Unknown fixed change time.** [Moustakides, 1986](https://doi.org/10.1214/aos/1176350164) ([equations (1)–(5), Theorem 1 and its application on p. 1383](https://www.ssp.ece.upatras.gr/moustakides/downloads/journals/seq1986.pdf)) proves optimality of Page's rule for independent observations from known pre- and post-change laws in Lorden's criterion. Minimize the worst conditional expected $(T-\nu+1)^+$ over change times $\nu$ and prior histories subject to $E_\infty T\ge\gamma$. The proof assumes an atomless likelihood ratio. The comments on pp. 1386–87 discuss randomizing on equality for atoms. A deterministic Bernoulli threshold need not attain an arbitrary target mean time to false alarm.
* **Random change time.** [Shiryaev, 1963, original §1, equations (8)–(9), Theorems 1–2](https://www.mathnet.ru/php/archive.phtml?jrnid=tvp&option_lang=eng&paperid=4645&wshow=paper) derives a posterior threshold for Bayesian risk and gives a condition for the prescribed false-alarm probability problem. [Veeravalli and Banerjee, §III-A, equations (7)–(16), Theorem 3.1](https://arxiv.org/pdf/1210.5552#page=10) give the geometric-prior formulation with $E[(T-\nu)^+]$ and $\Pr(T<\nu)\le\alpha$, stating the threshold result when equality can be attained. This probability and a no-change mean run length constrain different experiments.

For the first criterion, if every step through stopping is an attempt and post-change failures have constant conditional probability $1-p_1$, the expected number of post-change failures **including the triggering attempt** equals $(1-p_1)$ times the expected inclusive delay, also conditional on pre-change history. Indeed, reaching attempt $t$ is decided before observing $X_t$. Multiply its indicator by $1-X_t$, condition and sum for $t\ge\nu$. Counting wall time with holds loses this conversion. Neither theorem sets the false-switch frequency of a route that can return repeatedly.

## CROSS · What was measured on the radio

[Moeller, Sridharan, Krishnamachari and Gnawali, IPSN 2010, equation (5), §§4.1–4.5 and 5.1–5.2](https://www2.cs.uh.edu/~gnawali/papers/routesipsn2010.pdf#page=4) compare BCP with four-bit CTP on 40 Tutornet motes. BCP chooses the largest positive $(Q_i-Q_j-V\,\mathrm{ETX}_{ij})\bar R_{ij}$ and waits 50 ms when none is positive. The static tests use $V=2$. Local timings and ACKs update ETX and rate with 0.9 weight on the old estimates. Five retransmission attempts trigger weight recomputation, a different event from exhausting a packet's retry budget. BCP overhears backlog in data headers, uses floating LIFO queues and can send null packets. Both protocols use 34-byte data frames in the experiment. A queue sender sending periodic backlog broadcasts and withholding packets at nonpositive weight can [remain silent](../hybrid/recovery.md) even with a full queue. The [paired simulator](../hybrid/network.md) and its extensions need separate checks for that behaviour before comparison with BCP.

[Sections 5.2.3–5.4, Figure 10 and Table 1](https://www2.cs.uh.edu/~gnawali/papers/routesipsn2010.pdf#page=9) give the following comparisons. Rates are packets per second per source. Transmission counts use the paper's average transmissions per packet.

| Experiment | BCP | CTP | What changes |
|---|---|---|---|
| Static, 0.25 | 96.9% delivery, 2.39 transmissions | 99.9%, 2.65 | Different winners on the two metrics |
| Static, 1.0 | 3.12 transmissions | 2.99 | Load alone reverses the transmission ordering |
| Interference, 0.25, 10 s on and 20 s off | 88–96% delivery | 55–84% | Ranges over 30 s windows during 15 min of interference |
| Sink rotates every second among 17 positions, 0.25 | 99.6% delivery, 1.73 transmissions | 59.0%, 9.5 | Both metrics favour BCP under this mobility pattern |

[Gnawali et al., journal §7.3.12, Figure 27](https://www2.cs.uh.edu/~gnawali/papers/ctptosn2014.pdf#page=33) varied the tree margin on 54 Tutornet nodes, one packet every eight seconds per node for an hour per setting. On channel 16 churn and control overhead were high both below 1 ETX and above 2 ETX. Delivery cost rose above 2. The effect was weaker on channel 26. This challenges a monotone account of margin versus overhead. Churn includes responses to real changes, so it cannot stand in for false alarms under a fixed good link.

These are checks on possible explanations. The experiments vary load, topology, interference or margin. They do not vary independent link redraw intervals with the same capped retries and charged signalling on both sides. A crossing under that convention needs its own evidence. This comparison covers the linked sources and the pinned implementation only. It claims no priority.

## Connected nodes

- Uses [The local radio and the two forwarding rules](../sea/tree-model.md)
- Uses [Which parts of the age and feedback results follow from prior work?](age-literature.md)
- Enables [How many failures before the first switch?](../proofs/tree-detect.md)
- Enables [What one noisy acknowledgement buys between two report ages](../proofs/tree-lag.md)
- Enables [When the queue stops sampling its own route](tree-sweep.md)
- Enables [Which delays cost deliveries through finite buffers?](../proofs/tree-fix.md)
- Enables [Delivery and radio price switch at different coherence times](../proofs/tree-cross.md)
- Enables [When the queue sender stops learning, and how to keep it transmitting](../proofs/tree-silence.md)
- Enables [How long a route change takes to reach a fork](../proofs/tree-depth.md)
- Enables [When learning from departures costs a square root](../proofs/tree-rate.md)
- Enables [What does a failed attempt teach the next sender?](../../causeways/tree.md)
- Enables [What was checked in the local feedback cycle](tree-audit.md)
- [Research index](../../INDEX.md)
