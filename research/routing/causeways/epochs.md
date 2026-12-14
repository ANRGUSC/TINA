---
id: "causeway-epochs"
title: "When does local routing beat the best held route?"
state: "S8"
track: "causeway"
status: "verified"
branch_budget_remaining: null
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-epoch-entry", "proof-efficiency", "proof-horizon", "proof-visibility", "proof-tail-epochs", "proof-epoch-memory", "sea-lanes", "proof-epoch-compare"]
enables: ["audit-epochs"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/Epochs.lean", "theorems": ["Routing.Epochs.long_run", "Routing.Epochs.sender_independent", "Routing.Epochs.redraw_advantage", "Routing.Epochs.optimal_odds"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/EpochExamples.lean", "theorems": ["Routing.EpochExamples.compressed", "Routing.EpochExamples.controls", "Routing.EpochExamples.held_minima", "Routing.EpochExamples.carry", "Routing.EpochExamples.hidden", "Routing.EpochExamples.last_review", "Routing.EpochExamples.deviation", "Routing.EpochExamples.deviations", "Routing.EpochExamples.improvement_iff", "Routing.EpochExamples.endpoint"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/queue_epochs.py", "command": "python scripts/experiments/queue_epochs.py", "last_exit_code": 0}, {"path": "scripts/experiments/segments.py", "command": "python scripts/experiments/segments.py", "last_exit_code": 0}, {"path": "scripts/experiments/efficiency_epochs.py", "command": "python scripts/experiments/efficiency_epochs.py", "last_exit_code": 0}, {"path": "scripts/experiments/horizon.py", "command": "python scripts/experiments/horizon.py", "last_exit_code": 0}, {"path": "scripts/experiments/tail_epochs.py", "command": "python scripts/experiments/tail_epochs.py", "last_exit_code": 0}, {"path": "scripts/experiments/visibility.py", "command": "python scripts/experiments/visibility.py", "last_exit_code": 0}, {"path": "scripts/experiments/epoch_memory.py", "command": "python scripts/experiments/epoch_memory.py", "last_exit_code": 0}, {"path": "scripts/experiments/compare_epochs.py", "command": "python scripts/experiments/compare_epochs.py", "last_exit_code": 0}]}
extension_hooks: []
---

# When does local routing beat the best held route?

At a source with three outgoing paths, give a remote controller the complete history of link states and queues through the last epoch. It can predict interference, optimize for the horizon and remember every earlier decision. If it has to commit for the next three offers, **a small queue rule can still deliver more, reject fewer packets at the relays and spend fewer attempts per delivery**, all at once.

## What happens to a packet

The source has a reliable first hop to each of A, B and C. Each relay has a one-packet buffer and its own exit to the sink. All start empty, with A installed. Every slot brings one offer.

1. Changing routes installs the target and loses this offer. Staying makes one first-hop transmission. If its target is full, the offer is rejected.
2. Every nonempty relay tries its exit, including on setup slots. Live exits succeed. Blocked exits retain their packets. The exits operate in parallel.
3. After all $E$ three-slot epochs, deliver each remaining packet with one successful attempt. There is no earlier drain.

Let $Y$ be deliveries, $S$ setup losses, $J$ tail rejections, $F$ failed exits and $T$ data attempts. Then $Y=3E-S-J$ and $T=2Y+J+F$. We compare the ratio $\mathbb E T/\mathbb E Y$ of pooled counts. Reports and control traffic do not consume this data budget.

The mask lists the working exits. It is fixed for all three slots of an epoch. At each boundary copy the previous mask with probability $p$, otherwise redraw independently. On a redraw the probabilities of all exits working and of none working are each $1/32$. Each of the six other masks has probability $5/32$. Monitoring starts in this distribution. A redraw can repeat a mask. A larger $p$ means more predictable links.

## One local program

Keep a list initially ordered A, B, C. Before each offer, stay if the installed queue is empty or all three are full. Otherwise switch to the first empty relay in the list. Before exit service on every slot, including changes and rejections, move all occupied relays to the front, preserving the order within both groups. Then let the exits try. An empty relay that just served successfully now has priority over one that has gone untested for a long time.

The local program sees all three queue bits and its own choices. It never reads the mask. The held policy chooses once per epoch. Both pay the same lost offer on a change.

## Three simultaneous improvements

The [joint bound](../nodes/proofs/efficiency.md) holds for every positive $E$ if $p\le1/4$, and for every $E\ge32$ if $p\le1/2$. Here the held policy may know the **entire past**, including the mask just before traffic. It has no observation of a new innovation before committing. Every held policy loses on all three measures, including policies optimized separately for each measure.

For example, at $p=1/2$ and $E=32$ the local policy has fewer expected setup-plus-rejection losses. Recency cannot reject in the first five slots. A later rejection requires all three relays full, so every exit must have been blocked in the preceding slot. Its expected relay rejections are at most $91/32$ while every held rule incurs at least $8.5$. Its pooled cost is below $10/3$ while every held rule is above $10/3$. At the same persistence with only two epochs, one legal delayed policy already beats the local rule on pooled cost while delivering fewer packets. The horizon matters. The 32-epoch cutoff is sufficient.

For [ages 1, 2 and 3](../nodes/proofs/compare.md) at $p=1/2$, the exact first horizon at which this local policy beats every held rule on all three metrics is **four epochs**. At 32 epochs it delivers 85.05 of 96 offers on average. Separate optimization of the held policy gives at most 67.79 deliveries, at least 14.57 tail drops and at least 3.515 attempts per delivery (rounded). The local figures for the last two are 1.96 and 3.182. The local rule uses more attempts in total because it delivers many more packets.

The [best unconstrained local ratio](../nodes/proofs/floor.md) among rules with positive mean deliveries is $5/2$ for every persistence and horizon. It can be attained by changing paths until the very last slot, delivering only one packet. The simultaneous result uses the program above throughout.

## Where the delivery ranking reverses

Now give the held controller a dated report about **each** exit with any fixed positive integer delay in epochs, starting monitoring early enough to have all three before traffic. It can use the whole report history and its own decisions, with no service feedback. Optimize expected $S+J$ in both classes, allowing the queue-only competitor arbitrary memory as well.

For every $E\ge2$ there is [exactly one tie](../nodes/proofs/segments.md). Below the critical copy probability $p_E$ the queue-only optimum has fewer losses. Above it the held optimum has fewer. For fixed ages the distance $1-p_E$ is bounded above and below by positive multiples of $1/E$. Increasing any report delay cannot move the threshold down. Here are the [certified values](../nodes/proofs/horizon.md) for ages 1, 2 and 3, drawn on the redraw scale.

![Critical redraw rates at seven horizons](../epochs.svg)

The proof has four parts.

1. **Frozen advantage.** With no redraws the old reports reveal the live set. For $E\ge3$ this saves the held controller $5/32$ of a packet in expectation over the entire run. At $E=2$ it saves $4/32$. See [the exact endpoints](../nodes/proofs/frozen.md).
2. **Redraw penalty.** A held command to a blocked exit costs at least two offers. The local rule may instead find another queue. Start with cumulative held losses minus local losses. Subtract the number of free held buffers during a complete outage and subtract one more unit when the local installed exit is blocked. The adjusted difference never falls on a copy. On a redraw it gains at least $8/32$ in conditional expectation, greater than the entire initial allowance of $7/32$. Even a redraw entering the very first epoch suffices when that command is blind to it. See [the Lean comparison](../nodes/proofs/epoch-entry.md).
3. **One change of sign.** Keep the monitoring law fixed and average over all initial histories. Group histories by the number of redraws on the $E$ transitions entering traffic epochs, including the first. After dividing the expected difference by $p^E$, every positive-degree coefficient in the odds $(1-p)/p$ is positive for every held program against the local rule. Minimizing preserves strict increase. For the monitoring history, a controller can simulate less persistent old reports by replacing an older prefix with an independently generated chain having the lower persistence. This preserves correlation within that prefix. This supplies the [second monotonicity argument](../nodes/proofs/segments.md).
4. **Optimize both sides.** All possible ties lie above $p=4/5$. The [queue optimality proof](../nodes/proofs/queue-epochs.md) checks every possible single change of decision there, including histories after earlier deviations. It reduces the continuation to 21 cases and two bounded coordinates. In fact the local rule is optimal at every $E\ge3$ exactly for $p\ge(131-16\sqrt{67})/3$, about $0.01145$.

Why the $1/E$ scale? Each expected redraw contributes a fixed positive lower bound to the adjusted difference. To see the opposite bound, follow the latest complete mask and cycle among relays during a reported total outage. For fixed report ages a redraw disrupts this rule for at most a bounded number of epochs before the reports catch up. Storage changes the relative cost of each uninterrupted outage by at most three packets. The fixed initial advantage can thus be offset only when the expected number of redraws is bounded away from zero. The [estimates with constants](../nodes/proofs/segments.md) make both comparisons explicit.

## How far it extends

* **Missing or encoded reports.** Under a fixed calendar of strictly old, single-date reports, [a precise test](../nodes/proofs/visibility.md) determines whether a crossing exists. With raw bits, the first decision needs A and at least one other exit. With encoding, three distinct first messages can suffice and two cannot.
* **Memory.** For the held controller with report ages 1, 2 and 3, a [finite summary](../nodes/proofs/epoch-memory.md) suffices, yet at $p=1/2$ no fixed window of recent reports plus all past route choices is optimal at every horizon.
* **One realized run.** A [probability bound](../nodes/proofs/tail.md) controls the chance the held rule ever draws level again after a specified number of independent redraws.
* **Any number of parallel relays.** For $m$ unit relays, a hold of $L\ge2$ slots and an arbitrary joint redraw law, the optimal gap per offer differs by at most $m/L$ from the smallest expected fraction of held choices that pick a blocked exit while some exit works. See [the general estimate and its information assumptions](../nodes/sea/lanes.md). This is a family of data graphs. Shared downstream bottlenecks, contention and arbitrary multihop routes require separate arguments.

## What is checked

[Epochs.lean](../lean/Causeway/Epochs.lean) is the short formal entry. It proves the strict conditional redraw comparison and rational odds comparison for arbitrary families of programs with a fixed monitoring seed law. [EpochExamples.lean](../lean/Causeway/EpochExamples.lean) checks concrete packet histories. The full single-crossing and simultaneous comparisons combine Lean theorems, exact finite calculations and the linked mathematical arguments. The posterior decomposition, change of monitoring law and passage to real parameters are paper arguments. There is no claim of a full Lean formalization of the radio protocols or of these end-to-end conclusions.

From the routing directory, `uv run python scripts/verify.py --clean` rebuilds the Lean modules, audits public theorems, reruns the scripts with assertions enabled and validates the graph.

## Connected nodes

- Uses [From relay actions to a strict comparison of optimized losses](../nodes/proofs/epoch-entry.md)
- Uses [More deliveries with fewer attempts per delivery](../nodes/proofs/efficiency.md)
- Uses [Exact crossings with delayed reports and carried packets](../nodes/proofs/horizon.md)
- Uses [Which reports are enough to reverse the ranking?](../nodes/proofs/visibility.md)
- Uses [How often can the held policy catch up?](../nodes/proofs/tail.md)
- Uses [A finite controller can need arbitrarily old reports](../nodes/proofs/epoch-memory.md)
- Uses [When long holds favor queue observations on parallel relays](../nodes/sea/lanes.md)
- Uses [For these report ages, the fourth epoch changes the cost ranking](../nodes/proofs/compare.md)
- Enables [Independent checks of the all-horizon comparisons](../nodes/oracles/epochs-audit.md)
- [Research index](../INDEX.md)
