# Standing targets

[Overview](README.md) · [Ranked questions](FRONTIER.md) · [Proof index](INDEX.md) · [Reusable results](HOOKS.md) · [Workflow](skills/rising-sea-research-engine/SKILL.md)

Set 2026-12-16 after a reviewer-style read of cycles one through nine. Revised the same day after cycle ten: Targets 1 and 2 are corrected where that cycle refuted them, and Target 3 is new. This file is direction from the project owner. It is **not** rewritten at `S9`. The frontier queue is re-ranked every cycle; these targets change only when the owner changes them.

**How the workflow uses this file.** At `G0` and `S9` the strategist scores items with the usual rubric, then admits an item to the top three only if it names the target it advances and the rung of that target's ladder it would climb. An item that advances no target needs one sentence saying why it still deserves a slot. Nothing here is a claim. Every statement below is an aim, a conjecture or a sketch until a node proves or refutes it.

## Three senders

New work distinguishes three decision-makers. Earlier nodes keep their own names.

- **Remote controller.** A separate decision-maker that receives link reports after a delay and installs a route for an epoch. Called the held controller in cycles three through ten. It models centralized control and stays in scope.
- **Tree controller.** Each node chooses its own next hop from its own acknowledgements, a windowed link estimate and route costs broadcast by neighbours. It models collection-tree routing. Target 3 introduces it.
- **Queue sender.** Chooses from buffer occupancies. The existing version sees all occupancies every slot at no cost and remains an upper benchmark. A local version learns neighbours' backlogs only from what they transmit.

## Why redirect

The model is the limit on impact. Through cycle nine it had two hops, unit buffers, saturated sources, copy-or-redraw masks, no service feedback and the limit $r\to0$. Cycle ten widened the topology and storage, and showed that the absence of service feedback decides the headline comparison: [one delayed departure count caps the effective age of every report](nodes/proofs/age-receipt.md), and [one service bit per epoch reverses the finite example](nodes/proofs/age-joint.md). The comparison of senders is a comparison of information. Every new result must say what feedback each sender has.

## Target 1 · An age–capacity theorem for general networks (primary)

**Aim.** For a network whose feasible simultaneous transmissions form a known family, and whose controller holds link reports with age vector $\alpha$, give the best throughput $H(\alpha)$, an exact criterion for $H(\alpha)<Y$ (the capacity with live observation), and the marginal value of refreshing each report.

**In hand after cycle ten.** In the slow-redraw limit on a common redraw clock:

- [A general formula](nodes/proofs/age-payoff.md) for scheduled networks with finite stores, with a finite algorithm and an explicit error bound. Delay is free exactly when one schedule wins on every supported completion of each current observation.
- Concrete tests: [two stale links on a common circuit](nodes/proofs/age-structure.md) for matroids, [a pair changing each other's rank increment](nodes/sea/age-rank.md) for deletion-closed families, and [stale edges in two children of a parallel composition](nodes/proofs/age-series.md) for series–parallel sweeps.
- [The receipt law](nodes/proofs/age-receipt.md): with total departures reported at scaled delay $\delta$, throughput is $H((\min(\alpha_i,\delta))_i)$.
- [Refresh guarantees](nodes/proofs/age-refresh.md) on matroids and failures elsewhere.

The static matroid criterion has [a direct precedent](nodes/oracles/age-literature.md). Novelty rests on the hidden-clock argument, finite storage, interference and the receipt law.

**Ladder.**

1. **Any matroid.** Reached in the limit regime.
2. **Beyond matroids.** Reached in the limit regime. The circuit test [fails outside matroids](nodes/friction/age-circuit.md). On the conflict star with a current live centre and stale leaves the loss is $\min(P_{00},P_{11})$ in the joint posterior of the leaves. The product $(1-p_1)(1-p_2)$ first written here is the branch $p_1+p_2\ge1$ under posterior independence only. A hidden common redraw time makes independent fresh bits dependent in the posterior.
3. **Series composition.** Reached in the limit regime. The posterior of a path is a product over its links for independent link processes. On a common clock [it is not](nodes/friction/age-product.md). With stores that allow rerouting, the optimum is over periodic schedules, not fixed paths.
4. **Fixed $r$, independent clocks, buffers, arrivals.** Open and now the main gap. The receipt law and the product rule already fail on independent per-link clocks. Results stated only as $r\to0$ are identifiability statements.
5. **Price.** Open beyond the two-hop models. Every price result so far depends on compulsory unlimited retries.
6. **Refresh budget.** Partly reached. Open on series and parallel branches.
7. **Rates.** New. The error bounds give an upper bound of order $\sqrt r$ with constants that can be exponential in network size, and no lower bound. Find the sharp cost of learning from aggregate service feedback compared with per-link reports at a fixed redraw rate. A candidate form is an effective age $\min(\alpha_i,\delta+\text{identification time})$.
8. **Complexity.** New. Decide the hardness of computing $H$ and of the zero-loss test under interference. Find polynomial classes beyond matroids and approximation guarantees.

**Done means.** The receipt law, or an approximate version with explicit error, on independent link clocks at fixed $r$. A sharp rate for rung 7. A hardness result or a tractable class for rung 8.

## Target 2 · What queue feedback is worth (second bet)

**Aim.** Bound the price premium of a sender observing queues alone over a sender given more information, on the whole rate–price curve.

**In hand.** [Redraw notifications](nodes/proofs/return-flag.md) are worth at most $1/(s_*\rho)$ attempts per delivery for independent exits, and nothing at capacity.

**Stages.**

- **2a · Statistics known.** The bound $c/(s_*\rho)$ first proposed here against a sender that sees the mask is [false](nodes/friction/age-mask.md). It fails as rank grows with independent routes, and at rank one with correlation. Seeing the mask before service is worth much more than a notification. [The replacement](nodes/proofs/age-mask.md) bounds the premium by $(1-s_*)/(s_*t)$ on matroids of private multihop routes with reliable entrances, where $t$ is a conditional success floor. Open: shared relays, unreliable entrances and general correlated laws.
- **2b · Statistics unknown.** Open. In the [transfer experiment](nodes/proofs/age-transfer.md) 24 of 48 policies computed for one reliability missed the floor at another, all after optimistic assumptions. A parameter-free guarantee needs a learning stage.

**Done means.** For 2a, a premium bound beyond private routes. For 2b, a policy that needs none of the law's parameters with a proved guarantee on both rate and price.

## Target 3 · A tree controller with local acknowledgements and an estimator window

**Aim.** The remote controller is a poor model of collection-tree routing, where each node hears its own acknowledgements at once. What is slow there is the estimator and the spread of route costs. Give the theory of that pipeline and compare it with a queue sender on the same radio.

**Model to fix first.**

- **Lossy links.** Each link has a delivery probability that changes over time, with on/off as the degenerate case. Under pure on/off persistence one failed acknowledgement identifies a dead link and an averaging window has nothing to do. Per-link clocks are the default.
- **Acknowledgements.** The sender learns the outcome of each data attempt immediately, for the link it used and no other.
- **Estimator.** A data-driven estimate updated every $W$ attempts and smoothed with weight $\lambda$. A beacon-driven estimate for neighbours not in use.
- **Cost broadcast.** A node's route cost is its link estimate plus its parent's advertised cost, broadcast on a timer that may reset on a large change. Beacons can be lost and cost airtime.
- **Decision.** Least advertised cost plus link estimate, switching only when the improvement exceeds a margin $\theta$.
- **Retries.** A cap on attempts per packet, then a drop.
- **Same radio for the queue sender.** It hears its acknowledgements and learns neighbours' backlogs only from their transmissions, at a stated cost and delay.

Cycle one's [estimator](nodes/hybrid/estimator.md), [recovery](nodes/hybrid/recovery.md) and [paired simulator](scripts/experiments/network.py) are the starting point. Protocol defaults for $W$, $\lambda$, $\theta$, the beacon timer and the retry cap come from the primary sources, checked, and serve as anchors.

**Ladder.**

1. **Model and anchors.** One case where the tree controller should win, one where it should lose, and one degenerate case reproducing an existing result.
2. **Effective age.** Sandwich the tree controller between two remote controllers whose report ages are explicit functions of $W$, $\lambda$, $\theta$, the beacon interval and hop distance. Say what the sandwich loses, since acknowledgements cover only the link in use.
3. **Detection.** After a link degrades, count the failed attempts each sender spends before leaving it and how often each leaves a good link. A relay's backlog obeys the same reflected recursion as a cumulative-sum change detector. Test whether a backlog-differential rule is an optimal or near-optimal detector of a drop in service rate, and where a windowed average with a margin sits.
4. **Depth.** The age of an advertised route cost $k$ hops from a change, with and without a timer reset. Transient loops and count-up.
5. **Threshold.** In terms of link coherence time relative to $W$ and the beacon interval, when each sender wins on both delivery and attempts per delivery, with acknowledgements on both sides.
6. **Overhead and delay.** Attempts per delivery with a retry cap, beacon airtime and backlog signalling charged. Packet delay reported with rate and cost.

**Done means.** An effective-age law that lets Target 1's formulas apply to the tree controller with computed ages, a detection comparison with a proved optimum, and a threshold checked against the packet simulator.

## Parked

- **Control-loop timescale against coherence time.** Reframe the results as a general rule for when delayed central optimization loses to local reaction. This needs Target 1 through rung 4 first.
- **Machine-checked stochastic statements.** The Lean covers comparisons given schedules and certificates. The limits and constructions are written proofs. Closing that is a multiplier on the targets and does not lead any of them.

## Objections any target result must answer

1. **Service feedback.** State what acknowledgements or receipts each sender has. A comparison in which one side has none needs a reason.
2. **Free queue information.** The benchmark queue sender coordinates from all occupancies at no signalling cost. Price that signalling in airtime, or use the local queue sender.
3. **The limit and the clock.** State what holds at fixed $r$ and on independent per-link clocks.
4. **Retries.** State the retry rule. Price results under unlimited compulsory retries are a comparison case.
5. **Link model.** On/off links that hold within an epoch are a special case of lossy links.
6. **Prior work.** The [literature comparison](nodes/oracles/age-literature.md) credits precedents and claims no priority. Its citations and theorem numbers need checking against the sources by a person before any submission.
