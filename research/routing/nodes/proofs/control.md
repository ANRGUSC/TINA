---
id: "proof-control"
title: "When a control graph forces a strict queue penalty"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-ack", "sea-telemetry"]
enables: ["oracle-burst", "proof-locked", "proof-review"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/ControlCut.lean", "theorems": ["Routing.Telemetry.full_trace", "Routing.Telemetry.cut_sealed", "Routing.Telemetry.cut_blind", "Routing.Telemetry.graph_drops_iff", "Routing.Telemetry.graph_pooled_iff", "Routing.Telemetry.periodic_graph", "Routing.Telemetry.two_sensor_cut", "Routing.Telemetry.two_sensor_cost"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# When a control graph forces a strict queue penalty

A controller can know the entire history of every report and still incur strictly more drops than a sender with immediate feedback. One missing sign at the right slot suffices. The last slot matters for attempts even when it cannot affect drops.

## Which inputs can carry the preceding sign?

At slot $j$ one of two ports works. The known initial sign is $Z_0$. At each transition the working port stays or flips with independent weights $s>f>0$. Choose the action for slot $j$ before the new innovation. A local sender always attempts and learns from success or failure which port worked. It chooses $Z_{j-1}$ next.

Use directed control links with positive integer delays. Reserve $\ell=h+b$ slots for computation and sending the command from the controller $C$. Give each primitive input at node $v$ and slot $z$ a fixed dependence bound $q\le z$. It may encode **any function** of the sign history through $q$. An absent bound allows only data fixed independently of the signs. Use the same encoder, causal processors and decision rule throughout the run. A command may depend on the full controller history through its deadline.

For a walk of delay $d$ from $v$ to $C$, an input can reach the decision if $z+d+\ell\le j$. Require $q\le j-1$ for every such input at every positive slot. Say slot $j$ has a **cut** if every such $q$ satisfies $q\le j-2$. With periodic sensors measuring the current sign, check the latest usable timestamp of each sensor. An unreachable sensor or one with no usable sample passes. A delay $d+\ell\ge2$ suffices regardless of phase.

Include ACKs, queue readings, correlated proxies and information carried by silence. If the presence of a message depends on a sign, the dependence bound must cover that choice too. A local bit about $Z_{j-1}$ can invalidate a cut even if a remote state report takes ten hops. Fix an independent private seed before comparing the two histories. The innovation law is unchanged for each seed, so averaging preserves the strict comparisons against the fixed local predictor.

## Two exact tests

The queue starts empty with capacity $k+1$. Each of $n+1$ slots offers one packet before service. Full queues reject the offer. At the end all remaining packets drain reliably. Charge failed attempts, successful transmissions and the drain. The tests concern the largest class consistent with the dependence bounds, with reliable forwarding and no bandwidth limit.

| Strict advantage of the local predictor | Necessary and sufficient condition |
|---|---|
| Fewer expected drops than every controller, including controllers allowed to idle | $n\ge k+2$ and some slot $2\le j\le n$ has a cut |
| Lower pooled attempts per delivery than every controller required to attempt each slot | Some slot $2\le j\le n+1$ has a cut |

**Why the cut suffices.** Two histories differing only in $Z_{j-1}$ agree on every primitive input in the decision cone. Induction over causal updates forces the same action at $j$. This derives blindness even for an adaptive controller. The [queue comparison](../../lean/Sea/StrictForecast.lean) makes the loss strict at the stated thresholds.

**Why the cut is needed.** Whenever the cut fails, an eligible input can encode $Z_{j-1}$. One protocol forwards a flag per timestamp indicating a true sign. Since a timely source exists, the absence of its flag by the deadline implies a false sign. If every relevant slot passes this test the controller can copy the local predictor, starting from the known initial sign. For shorter bursts an alternating precomputed schedule can tie on drops. The necessity direction requires the freedom to reveal the sign. For a prescribed lossy encoding the cut remains sufficient.

## A third-slot cut

B reports every slot over one hop to C. C also samples locally at slots $1,5,9,\ldots$. Both observe the same sign. Sending the command takes one slot. Slot 2 can use the local sample at 1. Slot 3 can still see only through 1. With one buffer slot and flip probability $1/4$, the following figures compare the local predictor with a controller using the freshest sign, starting from $Z_0$.

| Offers | Local drops | Controller drops | Local attempts per delivery | Controller attempts per delivery |
|---:|---:|---:|---:|---:|
| 3 | $1/2$ | $1/2$ | $13/10$ | $27/20$ |
| 4 | $3/4$ | $7/8$ | $17/13$ | $7/5$ |

The controller's miss probabilities are $1/4,1/4,3/8,3/8$. With capacity one, sum all but the last miss probability for drops. Divide all expected failures by expected deliveries and add one for pooled cost. The third-slot cut forces higher pooled cost with three offers. A fourth offer also forces extra drops.

[ControlCut.lean](../../lean/Sea/ControlCut.lean) proves `full_trace`, `cut_sealed`, `cut_blind`, `graph_drops_iff`, `graph_pooled_iff`, `periodic_graph`, `two_sensor_cut` and `two_sensor_cost` in `Routing.Telemetry`. The last two prove the example's timing and universal comparisons. The table gives the separate arithmetic for the two named policies.

## Connected nodes

- Uses [Three sharp limits on optimal service with a finite buffer](ack.md)
- Uses [Which measurements can influence this command?](../sea/telemetry.md)
- Enables [Independent replay of optimal delayed service](../oracles/burst.md)
- Enables [Exactly when delays and fixed updates force a loss](locked.md)
- Enables [Which future reviews change the decision now?](review.md)
- [Research index](../../INDEX.md)
