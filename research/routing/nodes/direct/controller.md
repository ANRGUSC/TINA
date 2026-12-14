---
id: "direct-controller"
title: "One delayed observation can settle a routing decision"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-probe"]
enables: []
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Probe.lean", "theorems": ["Relay.Markets.Probe.Example.same_marginals", "Relay.Markets.Probe.Example.optimal_losses"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# One delayed observation can settle a routing decision

Start with a [fixed joint outage](../proofs/probe.md). Three relays have one place each. Four packets arrive. If a sender must distribute the first three packets before hearing back, one exit result can identify a safe fourth choice whenever the live set is either $\{0\}$ or $\{1,2\}$. Put one packet on each relay, beginning with 0. If the first exit worked, send there again. Otherwise choose 1. Every packet survives.

The same plan faces strictly positive risk when each nonempty proper subset is equally likely. For any first observation and backup, one of the six masks blocks both choices. Overfilling a relay earlier would already cost at least $1/2$ in expectation. The lower bound $1/6$ is attained by a distinct backup. Every marginal success probability is still $1/2$.

The formal [case split and general theorem](../../lean/Sea/Probe.lean) also cover unequal buffers and randomized plans. This construction motivates checking joint information before collapsing measurements to per-link probabilities.

## Connected nodes

- Uses [How many delayed exit bits prevent an overflow?](../proofs/probe.md)
- [Research index](../../INDEX.md)
