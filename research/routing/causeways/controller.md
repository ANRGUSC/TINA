---
id: "causeway-controller"
title: "What can an optimal controller recover from old reports?"
state: "S7"
track: "causeway"
status: "verified"
branch_budget_remaining: null
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-persistence", "proof-delegation", "proof-age-schedule", "proof-disruption", "proof-review", "direct-review", "proof-posterior", "oracle-burst"]
enables: ["audit-controller"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/RemoteControl.lean", "theorems": ["Routing.Telemetry.joint_drops_iff", "Routing.Telemetry.joint_pooled_iff", "Routing.Telemetry.joint_win"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Calendar.lean", "theorems": ["Forecast.Calendar.optimum"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/DecisionPaths.lean", "theorems": ["Routing.Decision.Law.path_regret", "Routing.Decision.Law.strict_iff_cut"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Review.lean", "theorems": ["Review.partition_invariance", "Review.switch_cuts"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Disruption.lean", "theorems": ["Forecast.Disruption.fixed_iff"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Delegation.lean", "theorems": ["Delegation.local_trace"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/RemoteCut.lean", "theorems": ["ControllerExamples.Cut.mixed_win", "ControllerExamples.Cut.held_marker"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/persistence.py", "command": "python scripts/experiments/persistence.py", "last_exit_code": 0}, {"path": "scripts/review.py", "command": "python scripts/review.py --self-check", "last_exit_code": 0}]}
extension_hooks: []
---

# What can an optimal controller recover from old reports?

On a three-relay network with delayed reports, **one simple local queue rule beats every held routing policy on both loss and attempts per delivery** when interference redraws rapidly. **One held policy beats every queue-only rule on both** when the same interference pattern is sufficiently persistent. Both sides pay to change paths. The two metrics cross at different rates.

Three questions require different arguments.

1. What can the controller know? Follow the directed paths carrying measurements and commands.
2. What can it change? A fixed path, a scheduled list of paths and a program that can use local ACKs have different capabilities.
3. What is the price? A charge per change, an unavailable transmission slot and a lost offer give different answers.

## A concrete reversal with three relay paths

A source sends to a sink via A, B or C. The relay buffers start empty, with room for one packet each. There is one offer per slot in each of two three-slot epochs, numbered 0 and 1. The three exits have a joint up/down pattern. At epoch boundaries the pattern is copied with probability $p$ and otherwise redrawn. A redraw gives weight 1 to each of the all-up and all-down patterns, and weight 5 to each of the other six. Draw the initial pattern from this law at epoch $-3$ and start reporting then. Every exit has availability $1/2$ for every $p$. Changing $p$ changes predictability without changing these marginals.

The controller knows the law and **every received report**. The latest readings for A, B and C are one, two and three epochs old. No other queue, reward or exit feedback reaches it. It installs one path per epoch and may choose the second after seeing the new reports. The local comparator sees current relay occupancies before each offer and can select a path each slot. Both start on A. Every path change loses the current offer. Otherwise the first hop always succeeds and is charged, even if a full relay rejects the packet. After admission, every nonempty relay tries its exit in parallel. This includes newly admitted packets and old residents during setup. All remaining residents drain at one attempt each. Loss includes setup losses and relay refusals. Pooled cost is total expected data attempts divided by expected deliveries, restricted to positive delivery.

Let the simple rule choose a least occupied relay, staying on ties when possible and then preferring A, B, C. Here all first-hop ETX values are one. The rule attains the **minimum queue-only loss** $(38-15p)/32$ out of six. Its pooled cost is $(14192+560p)/(4928+480p)$. Optimizing pooled cost alone gives the queue-only minimum $5/2$, attainable by sacrificing five offers.

| Range boundary, rounded | Below it | Above it |
|---|---|---|
| $0.444644$ | The simple rule beats every held policy on pooled cost | Some held policy beats the simple rule on pooled cost |
| $0.670924$ | Queue-only control has lower minimum pooled cost | Held control has lower minimum pooled cost |
| $0.945912$ | Queue-only control loses fewer packets at optimum | Held control loses fewer packets at optimum |

Each comparison ties at its exact root. Below the first root the **same simple rule** beats every held policy on both metrics. Above the last root the **same four-case held policy** beats every queue-only policy on both. Between the second and third roots the best delivery rate and best pooled cost belong to different classes. These are thresholds for this graph, information pattern, horizon and setup convention. Making switches free can reverse the loss ranking again.

![Persistence thresholds for drops and attempts per delivery](../persistence.svg)

[See the model and packet accounting](../nodes/direct/relay-hold.md) · [Read the interval certificate and policy](../nodes/proofs/persistence.md)

## What extends to arbitrary directed graphs?

Fix a directed graph with at least one finite source-to-sink walk. Use a finite weighted set of worlds and nonnegative integer arc costs, or rational costs with a common scale. Walk costs add across traversals. The worlds may have correlated links. Group them by everything visible before the decision. Within a positive-mass group, an optimal controller solves a shortest-path problem with **conditional mean arc costs**. Projecting the last reported values forward as constants need not solve it.

To compute the unavoidable excess over an oracle that knows the world, let $d_w(v)$ be the shortest distance from $v$ to the sink in world $w$, capped at the source's shortest distance. Give arc $uv$ the nonnegative cost

$$c_w(uv)+d_w(v)-d_w(u).$$

The distances cancel along a complete walk. Its total is exactly the walk's excess over that world's optimum. Take conditional means of these new arc costs and find the shortest walk. Its length is the **exact conditional price of missing information**. It is positive exactly when the zero-cost arcs cannot connect source to sink, equivalently when a directed cut has positive price on every forward crossing. This handles shared segments, ties, cycles and parallel arcs. For deterministic travel offsets include time in the state. Overflow and random service durations require their own dynamics.

[Posterior route proof](../nodes/proofs/posterior.md) · [Lean walk theorem](../lean/Sea/DecisionPaths.lean) · [Five examples](../anchors/controller.md)

## When do delays and holds force real tail drops?

Now isolate a congested forwarding choice. Exactly one of two ports works. Its identity flips independently each slot with probability $0<q<1/2$. The identity at slot 0 is known. The buffer starts empty with capacity $K\ge1$. One offer arrives before each service opportunity $j=1,\ldots,T$. A full buffer rejects the offer. A failed transmission retains the packet. Charge retries and the final reliable drain. A local sender uses the preceding working port. Its own previous choice and ACK reveal that port exactly.

**Find the usable information.** Let $D$ include the directed travel time to the controller, computation time and command travel time. An input generated at slot $z$ can affect slot $j$ only if $z+D\le j$. With periodic measurements of period $P$, phase $\phi$ and total delay $D$, the age at $j$ is $D+((j-D-\phi)\bmod P)$ after the first arrival. Before that, there is no report. A service $u$ slots later adds $u$ to the horizon. With a sufficient sign observation of age $a$, minimum prediction error is $(1-(1-2q)^a)/2$.

The controller can retain its full history and optimize any strategy. Assume it sees at most information through the previous slot. Include ACKs, queue measurements, proxies and informative silences. A **hidden date** is a slot $j\ge2$ at which every timely input depends at most on the sign history through $j-2$ and independent data. A **locked date** in a fixed calendar must repeat the previous action. For the converse, sensors may transmit any allowed history and the control graph has reliable links and unlimited message size.

| The local ACK rule strictly beats every eligible controller on | Necessary and sufficient condition |
|---|---|
| Expected tail drops, even allowing idle commands | $T\ge K+1$ with a locked date before $T$, or $T\ge K+2$ with a hidden date before $T$ |
| Pooled attempts per delivery, always attempting | A locked or hidden date through $T$ |

The first condition forces both improvements against every active controller. The last slot cannot change admissions. It can still waste an attempt. If idling is free, waiting for the final drain can reduce the ratio to one at the expense of delivery.

**Why one packet matters.** Each failure or idle slot counts as one miss. Drops equal the excess of misses in the first $T-1$ slots over $K-1$, truncated at zero. The ACK rule minimizes every increasing penalty on misses by assigning the more probable transition to the cheaper continuation. On a history of consecutive flips the rule alternates and keeps missing. A lock forces a deviation on that history. A missing bit forces a deviation on one of two histories, possibly after a hit. The latter needs one more offer for strict overflow. At $T=K+1$ a precomputed alternating sequence ties ACK on drops when changes are allowed before the final date. If only $r$ choices are permitted in the first $K$ slots, including slot 1, the optimal active risk becomes $q^r(1-q)^{K-r}$.

[Graph and calendar proof](../nodes/proofs/locked.md) · [Lean joint theorem](../lean/Sea/RemoteControl.lean) · [Minimal instantiation](../lean/Causeway/RemoteCut.lean)

For example, [two reporters](../nodes/proofs/ages.md) with different phases produce ages $1,2,3,4,4,2,3,4$. With $K=2$ and $q=1/4$, local ACK loses $0.8835$ packets on average over eight offers. The best delayed controller loses $1.8742$. Among always-active policies the minimum pooled attempts per delivery are approximately $1.2810$ and $1.5420$, respectively. [Different remote policies attain the two minima](../nodes/oracles/burst.md).

## A five-minute decision

Suppose instead that a switch has an **additive** cost $c$ in missed-service units. Hold the selected port until the next review. Minimize expected misses plus this same fee per change, under an exogenous report schedule with no terminal route charge. With $\rho=1-2q$, a sufficient observation of constant age $d$ and $H$ slots left, switching on disagreement is optimal precisely when

$$c\le\sum_{i=0}^{H-1}\rho^{d+i}.$$

Equality allows staying. The first decision is invariant to the partition of those remaining slots into review intervals. More frequent reviews can still lower total cost. With one opportunity per minute, age two minutes and price one, the break-even fee for a switch with five minutes left is $2.151424$ at $q=0.1$ and only $0.484375$ at $q=0.25$. In the latter case **even an arbitrarily long hold cannot justify switching**. If a fresher report is due soon, the first-action invariance can fail. These rates are illustrations.

A **physical blackout** gives a different threshold. Choose the initial port freely. Switching consumes one service slot. Before each request the controller knows the preceding true sign even after setup. Then at $T=K+1$ keeping the initial route minimizes drops exactly when $K\le2$ or $q\ge1/3$, for $0<q\le1/2$. A lower transmission ratio can accompany higher losses because setup suppresses attempts.

Finally, **a held program may still adapt**. Install a single bit and the instructions “stay on success, flip on failure.” The program exactly reproduces the local ACK trace for every possible sequence of signs. This removes any strict advantage forced by distance alone if local port changes are free.

[Review calculator](../nodes/direct/review.md) · [Repeated reviews](../nodes/proofs/review.md) · [Physical setup loss](../nodes/proofs/disruption.md) · [Delegated actions](../nodes/proofs/programs-feedback.md)

## Reproduce and interpret

From `research/routing` run `python3 scripts/verify.py --clean` with Python 3.12 and Lean 4.19.0. For just the persistence intervals run `python3 scripts/experiments/persistence.py`. The [audit](../lean/Audit/All.lean) checks the general Lean theorems, examples and algebraic tests. Exact Python enumeration generates the three-relay transition and policy coefficients. That generation is outside Lean. These calculations do not establish a universal ordering of deployed protocols or estimate a field network's persistence.

## Connected nodes

- Uses [Three sharp crossings on the same three-relay graph](../nodes/proofs/persistence.md)
- Uses [What can one installed program do with an ACK?](../nodes/proofs/programs-feedback.md)
- Uses [A mixed-age guarantee on actual packet schedules](../nodes/proofs/ages.md)
- Uses [When reconfiguration consumes a service slot](../nodes/proofs/disruption.md)
- Uses [Which future reviews change the decision now?](../nodes/proofs/review.md)
- Uses [Calculate optimal switching with several reporting clocks](../nodes/direct/review.md)
- Uses [When every possible route pays for missing information](../nodes/proofs/posterior.md)
- Uses [Independent replay of optimal delayed service](../nodes/oracles/burst.md)
- Enables [Independent checks of mixed reporting and reconfiguration](../nodes/oracles/controller-audit.md)
- [Research index](../INDEX.md)
