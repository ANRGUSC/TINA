---
id: "oracle-tree-oracle"
title: "Independent checks on local feedback and the crossover"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: null
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["anchor-tree", "proof-tree-lag", "proof-tree-detect", "proof-tree-depth", "proof-tree-cross", "proof-tree-silence", "friction-tree-detect", "friction-tree-cross", "oracle-tree-sweep"]
enables: ["oracle-tree-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/tree_oracle.py", "command": "python scripts/experiments/tree_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent checks on local feedback and the crossover

**Target 3.** The two crossover points pass an independent packet calculation. Two stronger claims fail. Changing the redraw clock can change the chance of delivering **nothing**, even where all six expected totals agree. A fixed failure sample can still leave the queue sender permanently silent on a perfect radio if the buffer is one place too small.

Run `python scripts/experiments/tree_oracle.py` from the routing directory. The [witness](../../scripts/experiments/tree_oracle.py) uses only the Python standard library. It implements the relevant [radio rules](../sea/tree-model.md) independently of the simulator, estimator, exact enumerator and stopping programs. The random runs deliberately reuse the seed convention. The other checks use integer or rational arithmetic.

## Packet accounting and anchors

**Pass.** Both arms of the [five original traces](../../anchors/ANCHORS.md) agree on drops, deliveries and attempts with the specified terminal drain. All [five collection-tree examples](../../anchors/tree.md) agree without a drain. In the direct comparison the old inclusive rule fails six times. With the five-attempt retained rule the first switch follows eight failures. In the delayed example, the first packet exhausts its two attempts at A. The stored cost 50 reaches the source in frame 4 even though the relay has already discarded that packet.

For the periodic runs both senders know their own immediate data acknowledgements. A radio success removes the packet at the sender even on overflow at the receiver. Both relays spend every eighth turn broadcasting, even on loss. The source sees only the cost or backlog that gets through, one frame later. The independent replay uses FIFO tuples with birth dates and attempts remaining, stores the whole observation word within each window and compares queue weights as fractions.

| Seeds | Redraw probability | Tree deliveries | Queue deliveries | Last queue data frame across runs |
|---|---:|---:|---:|---:|
| 1–12 | 1/8 | 11,890 | 1,012 | 381 |
| 101–112 | 1/8 | 11,702 | 1,061 | 426 |
| 1–12 | 1 | 11,039 | 20,456 | 2,047 |
| 101–112 | 1 | 11,057 | 21,124 | 2,047 |

The script checks the complete pooled counts, delay sums and 95th percentiles, as well as both winning signs on every paired seed. For the [sweep](tree-sweep.md) this covers the matched periodic settings with $W=5,P=8$ at these two redraw probabilities. At $1/8$ it checks both the old cache and the messages in flight at the horizon. All 24 local queue states certify permanent silence. Low counts or long trailing idle intervals alone would be insufficient.

## Exact crossover signs and a failed extension

**Pass for the stated totals.** For the [seven-frame burst](../proofs/tree-cross.md), branch at each actual transmission and propagate the four hidden sign pairs forward every frame, including idle frames. This gives 17,700 tree histories and 4,563 queue histories. The integer weights use a common radio denominator $4\cdot50^7\cdot20^{12}\cdot25^2$ including the initial signs. A skipped trial contributes its entire denominator.

Count actual sign changes. For independent fair redraws the probability factor of a particular hidden path with $j$ changed coordinates across the six boundaries is
$$
 (r/2)^j(1-r/2)^{12-j}.
$$
For a common redraw flag, count boundaries at which the pair changes. Each specified different pair has probability $r/4$, giving the factor $(r/4)^j(1-3r/4)^{6-j}$. Summing the paths gives the same polynomial under either clock for each sender's expected deliveries, attempts, delay sum, admission losses, retry losses and final stock.

The equality has a timing explanation. The first three source decisions prefer A. By the earliest possible switch in frame 3, both relays must broadcast. Thus only A's exit could have supplied data evidence before the last report. B's hidden sign is fair even conditional on all previous common flags. Given this prefix and the remaining entrance trials, all further source decisions are fixed. Relay overflow sends no feedback. Each exit has the same subsequent marginal law under either clock, and the six totals add contributions from the separate nodes. The joint law can still differ.

For each comparison polynomial $p(r)$ with positive sign favouring the tree, form $(1+y)^n p(y/(1+y))$, where $n$ is its degree. Positive $y$ covers the whole open redraw interval. The coefficient signs in increasing powers give an independent root count by Descartes' rule.

| Comparison | Degree | Coefficient signs | Result |
|---|---:|---|---|
| Deliveries | 6 | `++++---` | One root in $(0.58962115,0.58962116)$ |
| Transmissions per delivery | 10 | `++++-------` | One root in $(0.32370065,0.32370066)$ |
| Delay per delivery | 11 | `++++++++++++` | Tree throughout |

Exact evaluations give positive then negative signs at each bracket's endpoints. Dividing the transformed coefficients by the corresponding binomial factors and reversing them gives the Bernstein lists in persistence $1-r$. All 30 entries agree with the scaled [Lean inputs](../../lean/Sea/TreeCross.lean). The transfer from radio histories to these integers is a computational check.

**Fail for equality in distribution.** At $r=1/2$ the probability of zero deliveries under the common clock exceeds the independent-clock probability by
$$
 \frac{32978076279601774419}{1280000000000000000000000}
 \quad\text{for the tree},\qquad
 \frac{7577179491987}{6400000000000000000}
 \quad\text{for the queue}.
$$
Even this short experiment has positive probability of an undefined per-run price. The roots concern ratios of expected totals.

## Information, stopping and propagation

* **Feedback passes with the contrast condition.** For [two direct links](../proofs/tree-lag.md), maximize over four turns of ACK-only policies by propagating all four sign masses. Separately grant the signs two turns back and one selected ACK. The two possible probes give the same expected next optimum for every old sign pair tested. At $(d,z)=(4/5,1/4)$ and the boundary $(3/5,1/3)$ the ACK-only total reaches $1/2+3U$. At $(1/3,3/4)$ it falls short by $3289/36864$. This comparison fixes the initial reward at $1/2$ on both sides. A remote controller with pretraffic reports could already earn more at the first decision.
* **The integer detector list passes.** For each gain and candidate reflected level, propagate the minimum and maximum live costs at each statistic value until unchanged. Both single-observation cost updates are increasing in the weak sense, so these extremes are attainable. The largest live cost must be at most $20+\theta$ and the least cost on entering the alarm strictly larger. Once the all-failure cost stops increasing, no later first crossing is possible on that word. This recovers every fixed one-attempt interval in the [detection table](../proofs/tree-detect.md). The longer-window exclusions and the minimax converse remain mathematical arguments.
* **All three deadline optima pass.** Sum over the possible latent change dates at each ACK prefix. Count actual post-change failures through stopping, including the trigger. Charge a false alarm only before both the change and the deadline. For a penalty $c$, minimize $F+cA$ by backward induction, retaining the extreme false probabilities among ties. The exact penalties in the JSON give minimizers on either side of $A=1/10$. Their mixture attains the dual lower bound, giving $0.665213,1.686127,1.783141$ failures at hazards $1/32,1/8,1/4$. A false probability per trial cannot be substituted for the reciprocal good-link mean run length. The [physical counter](../friction/tree-detect.md) also needs sufficient space and retries until its alarm.
* **All four propagation rows pass.** For the [three-hop calculation](../proofs/tree-depth.md), propagate probability one frame at a time through frame 768. Track remaining hops, interval length, phase, scheduled offset and current sign. Preserve elapsed offsets at a fixed timer and cancel them on a reset. The residual mass is below $10^{-10}$ in each case. Conditional on this tail, another opportunity costs at most 32 frames and succeeds with probability at least $1/4$. The remaining mean is therefore at most $3\cdot32\cdot4$ frames. These bounds certify the printed rounding for both the mean and the chance of beating the independent redraw.

## What can stop the queue

**Pass for the [retained update](../proofs/tree-silence.md).** At a full, replenished exit with $K=16,V=2,W=5,g=1$, 16 consecutive failures from fresh counters give cost 84. Starting after one ACK takes 20 failures to reach 85. The twentieth is needed. The proof requires a positive gain, no independent repair of this estimate and a uniform conditional failure floor at actual attempts. It bounds the lifetime number of attempts. Arbitrarily long gaps between arrivals prevent a corresponding wall-time inference.

**Fail if the fixed rule's strict buffer condition is relaxed to equality.** Use $V=W=1,F=10$, perfect data and control links, one arrival every frame, synchronous period two, delay one, and the usual empty start. Then $H=1$. At $K=H+V=2$, each relay that accumulates one packet always keeps at least one. Once both advertise this, the full source has best numerator at most zero. The last data attempt occurs in frame 4. Over 64 frames there is one delivery and the final queues are $(2,1,1)$. Raising just $K$ to three gives 59 deliveries.

These tests leave open general unequal clocks, changing timer triggers, multiple overlapping route changes and estimation under actual contention. They check the chosen observation and airtime conventions. The [protocol comparison](tree-literature.md) describes where a deployed stack can behave differently.

## Connected nodes

- Uses [Five checks on a collection tree](../../anchors/tree.md)
- Uses [What one noisy acknowledgement buys between two report ages](../proofs/tree-lag.md)
- Uses [How many failures before the first switch?](../proofs/tree-detect.md)
- Uses [How long a route change takes to reach a fork](../proofs/tree-depth.md)
- Uses [Delivery and radio price switch at different coherence times](../proofs/tree-cross.md)
- Uses [When the queue sender stops learning, and how to keep it transmitting](../proofs/tree-silence.md)
- Uses [A backlog threshold stays within a constant factor of optimal](../friction/tree-detect.md)
- Uses [Equal means and coherence fix both winners](../friction/tree-cross.md)
- Uses [When the queue stops sampling its own route](tree-sweep.md)
- Enables [What was checked in the local feedback cycle](tree-audit.md)
- [Research index](../../INDEX.md)
