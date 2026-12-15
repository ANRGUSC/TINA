# Standing targets

[Overview](README.md) · [Ranked questions](FRONTIER.md) · [Proof index](INDEX.md) · [Reusable results](HOOKS.md) · [Workflow](skills/rising-sea-research-engine/SKILL.md)

Set 2026-12-16 after a reviewer-style read of cycles one through nine. This file is direction from the project owner. It is **not** rewritten at `S9`. The frontier queue is re-ranked every cycle; these targets change only when the owner changes them.

**How the workflow uses this file.** At `G0` and `S9` the strategist scores items with the usual rubric, then admits an item to the top three only if it names the target it advances and the rung of that target's ladder it would climb. An item that advances no target needs one sentence saying why it still deserves a slot. Nothing here is a claim. Every statement below is an aim, a conjecture or a sketch until a node proves or refutes it.

## Why redirect

The strongest results so far are the [circuit criterion for mixed report ages](nodes/proofs/multi-mixed.md), the [joint threshold below one mean redraw interval](nodes/proofs/multi-cross.md) and the [rank-independent bound on the value of redraw notifications](nodes/proofs/return-flag.md). Each is exact or universal on its model. The model itself is the limit on impact: two hops, unit buffers, saturated sources, copy-or-redraw masks and the limit $r\to0$.

The cycle-ten queue mostly sharpens exactness of the finite price program inside that model. The larger return is in widening the model while keeping statements of the same crispness.

## Target 1 · An age–capacity theorem for general networks (primary)

**Aim.** For a network whose feasible simultaneous transmissions form a known family, and whose controller holds link reports with age vector $\alpha$, give the best held throughput $H(\alpha)$, an exact criterion for $H(\alpha)<Y$ (the capacity with live observation), and the marginal value of refreshing each report.

**In hand.** On bipartite source–relay graphs the feasible relay sets form a transversal matroid, and [the mixed-age proof](nodes/proofs/multi-mixed.md) uses only rank, augmentation and basis extension. It gives $H=sM+\sum_i w_i e^{-\alpha_i}$, one greedy order optimal for every change date, the criterion "some circuit holds two relays of positive age", and submodularity of the value of making reports current.

**Ladder.**

1. **Any matroid.** Restate the criterion, the closed form and the greedy order for an arbitrary matroid of feasible live sets. Expected to be a rewrite of existing proofs. It fixes the abstraction for the later rungs.
2. **Beyond matroids.** Interference constraints are not matroids. A sketch to verify or refute first: three links where $a$ conflicts with $b_1$ and with $b_2$, with $a$ current and live and both $b$ reports stale. The circuits are $\{a,b_1\}$ and $\{a,b_2\}$, so no circuit holds two stale links, yet live observation gains $(1-p_1)(1-p_2)$ when $p_1+p_2\ge1$. If this stands, the circuit criterion is a matroid fact and the general criterion is open. Candidate replacement: delay is free exactly when, for every realization of the current links, one feasible set is optimal for all realizations of the stale ones.
3. **Series composition.** A multi-hop path delivers only if every link on it works. Under independence the posterior of a path is a product over its links, so ages compound along a path and compete across a circuit. Find the law on series–parallel networks before general graphs.
4. **Buffers, arrivals and finite $r$.** Buffers above one, unsaturated sources, Markov link states and the redraw probability held fixed. Record which statements survive and which constants move.
5. **Price.** Carry the joint rate-and-price comparison, and the threshold below one mean redraw interval, up each rung.
6. **Refresh budget.** Given a budget of report freshness, which reports should be refreshed? On matroids submodularity already suggests greedy selection. Decide whether that survives rungs 2 and 3.

**Done means.** One theorem covering at least rungs 1–3 with an explicit criterion and a computable $H(\alpha)$, a worked interference example that the matroid statement gets wrong, and a refresh rule with a proved guarantee.

## Target 2 · Queue feedback is nearly sufficient (second bet)

**Aim.** Show that a sender observing queues alone pays a bounded, small price premium over a sender given more information, on the whole rate–price curve.

**In hand.** [Notifications](nodes/proofs/return-flag.md) are worth at most $1/(s_*\rho)$ attempts per delivery for independent exits on any deletion-closed family, and nothing at capacity. [Correlated exits](nodes/proofs/return-gap.md) give a strict gap of at least $1/2603$ in one example.

**Stages.**

- **2a · Statistics known.** Extend the comparison from a notified sender to one that sees the mask itself, bound the premium under correlation instead of only exhibiting a gap, and carry the bound up the Target 1 ladder (matroids first, then series composition).
- **2b · Statistics unknown.** Find one queue policy that needs none of $s$, $r$ or the correlation law and stays within a stated factor or additive term of the optimum that knows them. Start by measuring how the existing optimal policies degrade when $s$ is misspecified.

**Done means.** For 2a, a premium bound of the form $c/(s_*\rho)$ against a mask-observing sender beyond two hops, plus a bound under correlation. For 2b, a parameter-free policy with a proved guarantee.

## Parked

- **Control-loop timescale against coherence time.** Reframe the results as a general rule for when delayed central optimization loses to local reaction. This needs Target 1 through rung 4 first.
- **Machine-checked stochastic statements.** The Lean covers comparisons given schedules and certificates. The limits and constructions are written proofs. Closing that is a multiplier on Targets 1 and 2 and does not lead either.

## Objections any target result must answer

1. **Free queue information.** The queue sender coordinates from all occupancies at no signalling cost. Price that signalling, or show the conclusions survive a stated cost.
2. **No service feedback for the held controller.** Give it acknowledgements and recompute.
3. **The limit.** State what holds at fixed $r$ and finite horizon.
4. **Prior work.** Position against throughput-optimal scheduling with delayed channel state, age of information, restless-bandit channel probing, stochastic probing and price-of-information results on matroids, and load balancing with stale information. These pointers are from memory and need a literature search before any claim of novelty.
