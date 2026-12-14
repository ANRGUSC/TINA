---
id: "proof-feedback"
title: "Sharp delay thresholds with arbitrary later feedback"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-15"
depends_on: ["sea-relays"]
enables: ["oracle-search", "proof-pooled", "causeway-routing", "hybrid-network", "open-attribution", "oracle-graphs", "proof-many", "anchor-controller"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/Delay.lean", "theorems": ["Relay.Delay.prefix_bound", "Relay.Delay.reveal_exact", "Relay.Delay.floor_attained", "Relay.Delay.retry_bound", "Relay.Delay.strict_of_drop", "Relay.Delay.both_iff", "Relay.Delay.pinned_iff", "Relay.Delay.five_then_reveal"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Sharp delay thresholds with arbitrary later feedback

[Delay.lean](../../lean/Causeway/Delay.lean) requires only that both hidden
worlds induce the **same first $m$ assignments**. The next $r=n-m$ choices
can depend arbitrarily on the hidden state, including its perfect revelation.
For $n>0$ the two exact thresholds for fewer expected rejections **and**
fewer pooled attempts per delivered packet are

| Comparison class | Minimum expected rejections | Fresh beats every member on both iff |
|---|---:|---|
| Prefix locked to preferred A | $p(m-K)^+$ | $p>0$ and $m>K$ |
| Any common prefix of length $m$ | $p(m-2K)^+$ | $p>0$ and $m>2K$ |

1. The prefix losses cannot be undone. A continuation sending only to the
   working relay attains the prefix losses. Splitting the prefix across
   both buffers as in the relay identity attains the second lower bound.
2. When $m\ge1$, the very first choice is independent of the hidden state
   given the old observation. It is blocked with probability at least $p$.
   Once a packet is there it costs a failed transmission in **every** slot,
   even after feedback. Thus $\mathbb E F\ge pn$.
3. Pooled cost is $1+(n+\mathbb E F)/(n-\mathbb E D)$. It equals $2+p$ for
   fresh feedback. A positive loss floor forces a strict ratio gap. For
   necessity a policy attaining zero losses ties on drops. At $m=0$ full
   revelation is allowed before the first choice.

The formal equivalences are `Relay.Delay.pinned_iff` and
`Relay.Delay.both_iff`. The latter includes
`Relay.Delay.five_then_reveal` for two places per relay and five blind
assignments. Every quantifier on the continuations is universal. A clock
delay does not identify $m$ without knowing the traffic and feedback path.
These proofs do not impose a lower bound on CTP's $m$.

## Connected nodes

- Uses [What can a sender know about the next relay?](../sea/relays.md)
- Enables [Independent search over schedules and information sets](../oracles/search.md)
- Enables [A second threshold for transmission efficiency](pooled.md)
- Enables [When does backpressure win on both metrics?](../../causeways/routing.md)
- Enables [A paired diamond simulation with feedback on both sides](../hybrid/network.md)
- Enables [Which mechanism explains the field advantage?](../friction/attribution.md)
- Enables [Independent enumeration of directed graphs and outage sets](../oracles/graph-checks.md)
- Enables [Two exact delay thresholds with arbitrary correlated outages](many-relays.md)
- Enables [Five mixed-age routing examples](../../anchors/controller.md)
- [Research index](../../INDEX.md)
