---
id: "sea-tree-model"
title: "The local radio and the two forwarding rules"
state: "S0"
track: "sea"
status: "verified"
branch_budget_remaining: null
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["hybrid-estimator", "hybrid-recovery", "hybrid-network", "proof-age-receipt", "oracle-age-audit"]
enables: ["anchor-tree", "oracle-tree-literature", "proof-tree-ack", "proof-tree-depth"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/tree_kernel.py", "command": "python scripts/experiments/tree_kernel.py", "last_exit_code": 0}]}
extension_hooks: []
---

# The local radio and the two forwarding rules

**Target 3, rung 1.** This specification fixes what the sender sees and when it may act. It extends the [paired experiment](../../scripts/experiments/network.py), the [integer estimator](../hybrid/estimator.md) and its [silent recovery problem](../hybrid/recovery.md). The parameters below define controlled experiments. No run is a measurement of deployed CTP or BCP.

## Information, traffic and timing

A directed edge $e$ has a hidden Bernoulli success probability $p_e(t)$ during frame $t=0,\ldots,N-1$. In the basic two-state version its values are $l_e,h_e$ with $0<l_e<h_e<1$. Draw the high state with probability $\pi_e$ initially, then independently at each boundary redraw it with probability $r_e$ and otherwise copy. The default is **independent** clocks per link. A common flag with fresh independent coordinates, complementary states on a common flag, fixed links, a single forced change and a deterministic tape are explicit alternatives. A redraw may preserve the state. For independent redraws the normalized autocorrelation at lag $j$ is $(1-r_e)^j$ when the variance is positive. We call $1/r_e$ frames the mean redraw interval. Neither a bit flip nor a failed transmission marks a redraw.

Conditional on the tape of probabilities, each potential data attempt has a fresh independent uniform draw. Pair the same draws, arrivals and reverse reception opportunities across senders, including unused draws. The seed is for reproduction only. On the diamond $S$ chooses $A$ or $B$, each of which forwards to $D$. The direct specialization ends at either receiver. A frame of duration $T$ has one reserved transmission opportunity each for $S,A,B$ in order. They do not collide. A new packet at the start of the frame has Bernoulli probability $a$, or use an explicit arrival sequence. Traffic stops at $N$. Report the remaining inventory separately, without a fictitious successful drain.

1. Start with empty FIFO buffers of $K$ places, discarding new arrivals to a full buffer. At the source decision all control messages due by that frame have arrived. Birth tags stay with the packet. Every packet has a fresh budget of $R$ attempts at each hop, carried across changes of parent. A failed attempt uses one unit and discards the packet if none remain. An idle turn changes no counter.
2. A data transmission produces an **immediate local acknowledgement** of radio success, only on the attempted edge. An acknowledged packet leaves the sending buffer. It is delivered at the sink or admitted at the receiver, where it can still encounter a full buffer and be discarded. A newly received packet may travel again later in the frame. No sender learns which other potential attempts would have succeeded.
3. On a relay's turn a due control broadcast uses its **entire** data opportunity even on loss. It carries a sequence number starting at one and either a route cost or current backlog. Sample its value before relay service. It arrives at $S$ in frame $t+D_c$ for integer $D_c\ge1$ on independent reception, with success probability the current reverse-link proxy (the corresponding entrance probability unless overridden). There is no separate acknowledgement of a broadcast. Silent neighbours reveal nothing. The sink's backlog and downstream cost are the known constant zero. In particular there is no free stream of relay queue lengths.
4. A [remote controller](../proofs/age-receipt.md) is a comparator. It observes the specified history of delayed true channel reports or service receipts and installs a command for $b$ turns. The original report-only benchmark has no feedback because it prices the reports alone. Each comparison specifies any extra receipts. The **tree controller** and **local queue sender** are separate policies in the same environment above. Both hear the same kinds of local acknowledgements. The free all-occupancies benchmark has access to all backlogs and can omit the paid messages. A particular greedy rule using that information need not beat every local policy. The upper bound is the optimum in the enlarged information class, which can emulate any local rule.

Use the same event order on longer directed graphs with a declared order of reserved turns and one control broadcast heard by eligible neighbours. In a line calculation a distance of $k$ means $k$ control transmissions, not the number of data hops left. A result with a different menu, arrival pattern, activation clock or observable states specifies the change.

## Estimation and choice

The executable [kernel](../../scripts/experiments/tree_kernel.py) uses integer tenths of an expected transmission count (ETX). Initial costs $e_e$ default to 10 and initial neighbour reports to cost 10 or backlog zero. The smoothing gain on a new observation is $\lambda=g/10$ with integer $0\le g\le10$. For a sample $z$ use
$$
 e\gets\lfloor((10-g)e+gz)/10\rfloor .
$$
Maintain a separate attempt count $n$ and acknowledgement count $s$ per edge. On an attempt increment both applicable counts. Below the threshold $W$ do nothing else. At $n\ge W$ with $s>0$ use $z=\lfloor10n/s\rfloor$ and zero both counts. With $s=0$ the **retain** option uses $z=10n$ and keeps the counts, so every subsequent failure updates again and the next success closes the run. The **fixed** option instead uses the failure sample $F$ and clears the window. **Legacy** uses $W=1$ and $F=50$ with the fixed rule. Integer arithmetic is unbounded. The per-packet cap is separate from these counters.

On a received neighbour transmission, let $j$ be the number of sequence positions since the last beacon update, counting losses, and $c$ the number heard in that span. Once $j\ge B$, smooth the inbound quality $q$ (initially 250) using the same integer rule with sample $\lfloor250c/j\rfloor$. Blend a second time into the link ETX with sample $\lfloor2500/q\rfloor$ if $q\ge10$ or 65535 otherwise. Begin a new span. The model assumes reciprocal quality, fixed mature neighbours, no counter wrap, no eviction and no long-gap reinitialization. A missed broadcast by itself updates nothing. This supplies evidence on unused entrances. The relay-to-sink edge has no competing next hop and uses its data observations only.

* **Tree controller.** Add local $e_{ij}$ to the last advertised cost of $j$. At each nonempty data opportunity compare the least sum with the current parent's sum. Switch only for a reduction **greater** than the margin $\theta$ in tenths, and clear the new parent's two data counters. The initial incumbent is specified by the tie preference. The inclusive variation permits equality at a positive margin. Route costs are recomputed from the stored quantities. There is no extra periodic route-selection clock here.
* **Queue sender.** Let $Q_i$ be the sender's backlog and $\hat Q_j$ the last message from $j$. Use the maximum **positive** value of $(10(Q_i-\hat Q_j)-V e_{ij})/e_{ij}$ and otherwise wait. Dividing by ETX weights the differential by a service-rate proxy. Ties use a fixed preference. Apply the same rule with zero downstream backlog at a relay. The basic comparison shares $W,g,F$ and the update convention. Variants specify a faster queue estimate $W_q$ and mode explicitly. Waiting supplies no data sample. No null packets, eager flush or forced departure can erase the resulting residual queue.

## Control clocks and source anchors

A control clock starts at frame zero with interval $I=I_{\min}$. It sends once at an offset drawn uniformly from $\lfloor I/2\rfloor,\ldots,I-1$, then at the interval end begins a new interval of length $\min(2I,I_{\max})$. Jitter off uses offset $I-1$. A reset starts a fresh minimum interval at the triggering frame and cancels any pending emission. Fixed periodic service sets both limits to $P$. Control seeds are separate from the radio tape. On the diamond the tree reset variant tests the absolute change in the local relay cost against a threshold $J$ between successive relay decisions. Zero disables resets. This is a sensitivity test, since a concrete stack has several other reset triggers. Backlog broadcasts use a fixed period unless explicitly varied. An externally supplied calendar takes precedence.

The code reference is TinyOS at [a59dd13](https://github.com/tinyos/tinyos-main/tree/a59dd13dde8192ee06c004bc90167213acec56ea). The named settings are anchors, not estimates fitted to a sweep.

| Quantity | Reference value and interpretation |
|---|---|
| Data and beacon estimates | [Four-bit source](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/4bitle/LinkEstimatorP.nc#L72-L91) uses $W=5,B=3,g=1$. The literal old weight is 9/10. [Data arithmetic](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/4bitle/LinkEstimatorP.nc#L280-L304) retains an all-failure count. [Beacon quality](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/4bitle/LinkEstimatorP.nc#L321-L387) uses sequence gaps. The [four-bit paper](https://geometry.stanford.edu/lgl_2024/papers/fgjl-fbwle-07/fgjl-fbwle-07.pdf) Fig. 5 illustrates five and two. |
| Margin | [TreeRouting.h](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/TreeRouting.h#L4-L11) and [normal branch](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpRoutingEngineP.nc#L337-L366) use a strict 15 tenths. The paper's inclusive wording and the cycle-one rule are separate cases. The source also has congestion and parent eligibility exceptions. |
| Beacon clock | [Router wiring](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpP.nc#L146) passes 128 and 512000 [binary millisecond ticks](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/doc/txt/tep102.txt#L75-L78), nominally 0.125–500 seconds. [The timer logic](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpRoutingEngineP.nc#L174-L211) samples the latter half. The 8192-tick route timer is distinct. The [CTP paper](https://www2.cs.uh.edu/~gnawali/papers/ctpsensys2009.pdf) describes 64 ms to one hour. |
| Retry rule | [Forwarding constant](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpForwardingEngine.h#L90) and [failure path](https://github.com/tinyos/tinyos-main/blob/a59dd13dde8192ee06c004bc90167213acec56ea/tos/lib/net/ctp/CtpForwardingEngineP.nc#L536-L555) give 30 unsuccessful radio attempts on the pinned path. The CTP paper describes up to 32 retransmissions. We model $R=30$ attempts, without radio-driver errors. |
| Queue control | The [BCP paper](https://geometry.stanford.edu/lgl_2024/papers/mskg-rwrbcp-10/mskg-rwrbcp-10.pdf) motivates $V=2$, the weighted differential and local acknowledgements. The explicit periodic backlog messages replace opportunistic overhearing here. They occupy turns even with no data. |

A reference configuration takes $T=32/1024$ seconds per **frame**, giving four to 16000 frames for the pinned timer, $J=20$, $P=8$ for the queue sender, $D_c=1$, $K=16$, $V=2$ and $R=30$. These time conversions and the workload are modelling choices. A five-attempt window counts opportunities actually used, so even a fixed $T$ gives no constant time per estimate. Always distinguish a duty cycle from propagation time.

## Accounting and scope

Report delivered packets divided by $N$, total data and control transmissions divided by deliveries (undefined with zero deliveries), latency in frames including both endpoints for the delivered cohort, drops at each full buffer, cap drops and final stock. Pool counts before dividing. No packet can be counted in two end categories. In particular a faster mean among survivors need not mean better delay for the offered cohort. One paid control turn has the same duration as a data turn including its acknowledgement, an explicit convention. The benchmark price never charges a failed attempt twice.

The original channel tape, ordered turns, ACK before admission, queue penalty and counters supply the starting point. The packet tags, losses, service cap, two-level estimator and paid delayed messages extend that experiment. Later results state any restricted observation, service or clock variant locally. None imports a remote optimum as a property of local routing.

## Connected nodes

- Uses [Deriving a reaction lag from live link feedback](../hybrid/estimator.md)
- Uses [What wakes a held queue after interference clears?](../hybrid/recovery.md)
- Uses [A paired diamond simulation with feedback on both sides](../hybrid/network.md)
- Uses [Delayed departure counts cap the effective age of every report](../proofs/age-receipt.md)
- Uses [What was checked in the age and feedback cycle](../oracles/age-audit.md)
- Enables [Five checks on a collection tree](../../anchors/tree.md)
- Enables [What CTP, BCP and quickest detection already establish](../oracles/tree-literature.md)
- Enables [The value of delayed path receipts on independent link clocks](../proofs/tree-ack.md)
- Enables [How long a route change takes to reach a fork](../proofs/tree-depth.md)
- [Research index](../../INDEX.md)
