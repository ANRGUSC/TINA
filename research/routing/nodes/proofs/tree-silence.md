---
id: "proof-tree-silence"
title: "When the queue sender stops learning, and how to keep it transmitting"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["anchor-tree", "oracle-tree-sweep", "hybrid-recovery", "proof-tree-cross", "oracle-tree-literature"]
enables: ["oracle-tree-oracle", "causeway-tree"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/TreeSilence.lean", "theorems": ["Sea.TreeSilence.blend_mono", "Sea.TreeSilence.floor_cost", "Sea.TreeSilence.fail_valid", "Sea.TreeSilence.clear", "Sea.TreeSilence.empty_run", "Sea.TreeSilence.run_succ", "Sea.TreeSilence.initial_cost", "Sea.TreeSilence.clean_lower", "Sea.TreeSilence.run_add", "Sea.TreeSilence.bound", "Sea.TreeSilence.shutdown", "Sea.TreeSilence.no_more"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/TreeExample.lean", "theorems": ["Routing.TreeExample.crossing", "Routing.TreeExample.clean_block", "Routing.TreeExample.silent_exit", "Routing.TreeExample.tight_window"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/tree_silence.py", "command": "python scripts/experiments/tree_silence.py", "last_exit_code": 0}]}
extension_hooks: ["H86"]
---

# When the queue sender stops learning, and how to keep it transmitting

**Target 3, rungs 5–6.** In the [local radio](../sea/tree-model.md), the retained failure count can give a finite **lifetime** expected number of deliveries at every fixed redraw probability. This conclusion survives perfect backlog information for the same decision rule. Replacing just the all-failure update restores positive long-run service given sufficient buffer space and recurrent successful observations. The distinction explains why extrapolating the [observed reversals](../oracles/tree-sweep.md) by coherence time alone is unsafe.

## A finite-horizon bound independent of the clock

Consider a last-hop edge on which the queue sender requires $10Q>Ve$ to transmit. Here $Q\le K$ is the local backlog, $e$ the integer estimate, $V>0$ and $K<\infty$. The sink has known zero backlog. Data ACKs arrive immediately on just this attempted edge. Assume $e\ge10$, the retained update with $W\ge1$ and gain $1\le g\le10$, no counter wrap, and **no other updates or resets on this edge**, including on a cap drop. Conditional on all history at the choice of each attempt, failure has probability at least $\eta>0$. In particular the two-state lossy model permits $\eta=1-h$ at every $r$, on separate clocks or a common clock. Arbitrary arrival times, interactions at other hops, control losses, delayed backlog advertisements and every positive retry cap are allowed.

From empty counters and estimate 10, let $b$ be the first number of consecutive failures at which $Ve\ge10K$, with $b=0$ if already blocked. It is finite. For $n\ge W$ the retained sample is $10n$, so the updated integer cost is at least $gn$. Put $L=W-1+b$ when $b>0$. From any valid state, at most $L$ consecutive **attempted** failures suffice to prevent all further attempts. Indeed, a partial window containing a success clears after at most $W-1$ more failures, leaving $e\ge10$. From zero successes and nonnegative count, after $j$ failures the count is at least $j$. Until the clean run updates, 10 is a lower bound. After that, monotonicity in old cost and sample shows that the clean run is a lower bound at every step. Once blocked even at $Q=K$, the estimate cannot change. Waiting, more arrivals and even a permanently repaired radio cannot unlock the edge.

Write $A_N$ for attempts by frame $N$. If $b=0$ there are none. Otherwise for every integer $j\ge0$,
$$
 \Pr(A_N>jL)\le(1-\eta^L)^j,\qquad
 E A_N\le\min\{N,L/\eta^L\}.
$$
Use independent uniforms indexed by actual attempts, with failure whenever a uniform falls below $\eta$. This coupling samples the correct conditional law, completing unused uniforms independently. A block of $L$ small uniforms rules out going beyond that block whether or not every attempt occurs. The disjoint blocks are independent. Sum the tail bound. This proof avoids conditioning on the future existence of an attempt. It also bounds lifetime attempts by taking $N$ to infinity. It gives no such bound on the **time** of the last attempt.

Sum over a finite cut of such exits to obtain a bound $C$ on expected cumulative deliveries, without any independence across exits. Expected rate is at most $C/N$ and the total number of deliveries is finite almost surely. For a synchronous period $P\ge2$ on the diamond, the two backlog broadcasts alone cost $2\lfloor N/P\rfloor$. Whenever expected deliveries are positive, pooled price is at least $2\lfloor N/P\rfloor/C$. Free observation removes this price argument but leaves the delivery bound for the same rule. An optimal sender with all occupancies can choose a different rule.

**The counterpart with service.** Suppose a fresh packet is offered with probability at least $a>0$ and each data trial succeeds with probability at least $p_0>0$, conditional on the past. Use the model's exogenous arrivals and fresh independent radio draws. The tree controller always tries a parent if it has a packet. On each simultaneous nonbroadcast frame an offer guarantees a packet at the source, even under overflow. A successful entrance makes the selected relay nonempty even if admission fails. That relay attempts and may deliver an older packet. Thus the expected tree count is at least
$$
 a p_0^2\big(N-\lfloor N/P\rfloor\big)
$$
and price at most $3N$ divided by this bound. This lower bound is for a fixed periodic calendar. It also works with the count of simultaneous data frames for any calendar known before the fresh arrival and data trials. Thus, eventually, the tree wins both metrics at **every** coherence time in this periodic comparison, despite an early queue win in the [fast anchor](../../anchors/tree.md). It does not follow that its delivered packets have lower delay.

A simple repair gives the same service proof without replacing any estimator. Reserve one simultaneous data frame per $M$ frames on which the source must try some parent and each nonempty relay must transmit, even at nonpositive weight. This costs real data turns. It gives $a p_0^2\lfloor N/M\rfloor$ expected deliveries at minimum. This is a different policy, and is not used to compute the baseline prices.

## Why changing only the failure rule can suffice

Here is a second repair for the diamond with **no compulsory exploration**. Use the fixed failure sample $F$ at the queue sender, positive gain, $W\ge1$, $B\ge1$, initial ETX 10, $V$ a positive integer and fixed synchronous period $P\ge2$ with delivery lag $D_c\ge1$. Let
$$
 U=\max(10W,F),\quad H=\lfloor VU/10\rfloor,\qquad K>H+V .
$$
Every exit estimate stays at most $U$, since each data window clears and contains at most $W$ trials. A relay holding more than $H$ packets transmits at its next data turn. The entrance estimates can still be high because of lost beacons. Assume conditional probabilities of a fresh offer, potential ACKs on all four edges and both potential control receptions are each bounded below by $\xi>0$ even after revealing the other fresh trials in sequence. This holds in the independent-radio model when the corresponding probabilities are bounded away from zero, for any redraw rate. Start with empty queues or any reachable state.

**Recovery during silence.** On an interval without source attempts, sufficiently many consecutive received beacons lower both entrance estimates to 10. The first $B$ consecutive messages suffice to finish any sequence span including an earlier loss. Each complete span thereafter has quality sample 250. The quality update increases an integer quality below 241 by at least one and preserves the region $[241,250]$. In this region the ETX sample is 10. An estimate above 10 then falls by at least one per complete span. Hence $J=B(1+241+\max(U,65535))$ consecutive receptions per neighbour suffice. This loose deterministic bound includes the worst permitted prior entrance estimate.

Choose $S=K+D_c+(J+3)P+2$, $n=(2H+1)(S+1)+P$. Consider a block of $n$ frames with an offer and all potential transmissions successful on every frame, of conditional probability at least $\xi^{7n}$. If there is no delivery, through the last data frame each relay must have at most $H$ packets **after every source turn**. Otherwise it would deliver by that last data frame. There are no departures or retry drops on this event without delivery, and no successful entrance can overflow a relay because $H<K$. Thus at most $2H$ source transmissions occurred through that date. Among the first $(2H+1)(S+1)$ frames there must be a run of at least $S$ silent source turns. In this run the source fills, enough fresh beacons arrive to give cost 10 and advertised backlogs at most $H$, and a further source turn remains. The weight is positive since $K-H>V$. This contradicts silence.

Consequently the expected count is at least $\lfloor N/n\rfloor\xi^{7n}$ and the long-run pooled price is finite. The constants establish positivity only. In the reference setting $K=16,V=2,W=5,F=50$, we have $H=10$. For gain one and $B=3$, 89 clean complete spans suffice after clearing an old span. The same rule with the retained update instead hits $e=76,84$ at failures 15 and 16 from clean counters. Here $b=16$ and $L=20$. The bound on the first blocking run can therefore concern small counts even though an unbounded counter is used in the general model.

## Evidence and limits

[tree_silence.py](../../scripts/experiments/tree_silence.py) checks 13,824 partial-window fixtures. On a separate deterministic tape, offer one packet per frame, receive every entrance and control transmission, fail both exits for 512 frames, then allow all successes for 512 more. Use period eight. Under caps 1, 5 and 30 the retained queue sender with paid or free backlog information makes 15 or 16 attempts at each exit and none after repair. Both relays have at least 14 packets. A relay may stop **before** the universal threshold because the source also waits. With cap 30 the fixed local rule delivers 528, the retained tree 450 and the retained local rule zero. The script checks every count through the shared simulator. The general probability, recovery and price arguments above are written proofs.

The [BCP experiments](../oracles/tree-literature.md) included overhearing, floating queues and null packets. Permanent silence would be a poor explanation for sustained service on those testbeds. This is a vulnerability of coupling the chosen estimator to the positivity rule with no independent refresh, not a claim that BCP used that coupling. A remote controller choosing a command from receipts need not obey the rule either.

**Lean boundary.** [TreeSilence](../../lean/Sea/TreeSilence.lean) proves the partial-window clearing, clean lower bound, sufficient run and no further sending on arbitrary bounded occupancy sequences. [TreeExample](../../lean/Causeway/TreeExample.lean) specializes the bounds in `clean_block`, `silent_exit` and `tight_window`. These files do not formalize the coupling, the positive-rate repair or the signalling law.

## Connected nodes

- Uses [Five checks on a collection tree](../../anchors/tree.md)
- Uses [When the queue stops sampling its own route](../oracles/tree-sweep.md)
- Uses [What wakes a held queue after interference clears?](../hybrid/recovery.md)
- Uses [Delivery and radio price switch at different coherence times](tree-cross.md)
- Uses [What CTP, BCP and quickest detection already establish](../oracles/tree-literature.md)
- Enables [Independent checks on local feedback and the crossover](../oracles/tree-oracle.md)
- Enables [What does a failed attempt teach the next sender?](../../causeways/tree.md)
- [Research index](../../INDEX.md)
