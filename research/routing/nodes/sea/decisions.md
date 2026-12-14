---
id: "sea-decisions"
title: "What is a complete transcript worth?"
state: "S2"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-information", "sea-telemetry"]
enables: ["oracle-age", "proof-probe", "sea-forecast", "proof-posterior", "proof-simulation", "direct-relay-hold", "proof-polynomial"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Decision.lean", "theorems": ["Routing.Decision.Law.bound", "Routing.Decision.Law.optimal_iff", "Routing.Decision.Law.attain", "Routing.Decision.Law.finite_attain", "Routing.Decision.Law.lottery", "Routing.Decision.Law.oracle_tie_iff", "Routing.Decision.Law.dominance_iff", "Routing.Decision.Law.refinement_strict_iff"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# What is a complete transcript worth?

Group the possible network traces $w$ by the exact messages $H(w)$ visible before a commitment. Include all the timestamps and valuable silences. An action $a$ can be a route, a schedule for a whole batch or a contingent forwarding rule, with its permitted inputs specified. The controller knows the law and can optimize without resource limits. If the action is a rule, its loss must include everything that happens when that rule runs. This avoids treating an observation that depends on a future action as information available now.

Give each trace nonnegative integer mass $m_w$ and let $L(w,a)$ be a nonnegative integer loss. This includes rational data after scaling. The minimum **total** loss is

$$V(H)=\sum_x\min_a\sum_{w:H(w)=x}m_wL(w,a).$$

Divide by total positive mass for an expectation. Each transcript class needs just one choice. Its minimum exists for any nonempty action space by well-ordering, even for arbitrarily long walks. The choices combine into a policy. Mixing policies with a private seed independent of the world only averages their risks. A split among paths has this interpretation for linear costs on a packet. For congestion, the split itself should be an action with its own loss.

Suppose finer reports $Y$ determine $H$ on the support. They cannot hurt. They **strictly** improve the optimum exactly when some positive class of $H$ has no action simultaneously optimal for every positive subclass of $Y$. Indeed the excess is a sum of nonnegative terms. It vanishes only when each chosen action minimizes every constituent term. Apply this to $Y=w$ to test the value of perfect information. Ties are essential.

Conversely if $Y$ can match or beat $H$ for every action space and every loss depending on the whole trace, let the task be to reproduce $H$. Zero error forces recovery of $H$ on the support. This last converse need not hold if losses can depend only on a smaller target, such as the current link state.

See [Decision.lean](../../lean/Sea/Decision.lean) in `Routing.Decision`, especially `Law.attain`, `Law.lottery`, `Law.refinement_strict_iff` and `Law.dominance_iff`. The constructive finite-menu minimizer is `Law.finite_attain`. A single transcript comparison requires no Markov hypothesis or link independence.

## Connected nodes

- Uses [Two limits on information advantages](information.md)
- Uses [Which measurements can influence this command?](telemetry.md)
- Enables [Common walks, discarded samples and correlated exits](../oracles/age.md)
- Enables [How many delayed exit bits prevent an overflow?](../proofs/probe.md)
- Enables [Prediction at the age of actual use](forecast.md)
- Enables [When every possible route pays for missing information](../proofs/posterior.md)
- Enables [When can one report simulate another?](../proofs/simulation.md)
- Enables [A change in the ranking on three relay paths](../direct/relay-hold.md)
- Enables [Certifying a policy comparison on a whole interval](../proofs/polynomial.md)
- [Research index](../../INDEX.md)
