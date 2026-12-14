---
id: "proof-cycles"
title: "Every warm burst has the same service limit"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-saturation", "hybrid-recovery"]
enables: ["refuted-early", "proof-programs", "proof-distance", "proof-graph-cases", "proof-interruptions"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Cycles.lean", "theorems": ["Pressure.episode_exists", "Pressure.Episode.endpoints", "Pressure.Episode.cold", "Pressure.Episode.warm", "Pressure.History.warm"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "anchors/scripts/graph_anchors.py", "command": "python anchors/scripts/graph_anchors.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Every warm burst has the same service limit

Close the exits, start empty, fill to saturation, stop arrivals, then
enable the exits and settle. No held packet is released by fiat. Let

$$R=E\wedge B,\qquad W=|E|-|R|.$$

The first complete cycle leaves $R$ residents by location and delivers
$W$ packets. Starting at $R$, any burst length $n$, including zero,
delivers $\min(n,W)$ and drops $(n-W)^+$ over its fill and recovery.
The next cycle starts at $R$ again. Thus, for any sequence of complete
recoveries, both counts add exactly across the subsequent bursts.
Packet identities and elapsed times do not follow from this statement.

**Short bursts are the surprising case.** Their settled intermediate
state $y$ can depend on scheduling. Yet $R\le y\le E$. The recovery
formula gives $y\wedge B=R$ by taking coordinatewise min on both sides.
Conservation fixes the delivered count even though forwarding decisions
can differ. The argument works for any fixed directed graph, including
disconnected vertices and cycles.

[Cycles.lean](../../lean/Sea/Cycles.lean) proves `Pressure.Episode.cold`,
`Episode.warm` and `History.warm`. A cycle always exists by
`episode_exists`. At the tandem with capacities 11 and penalties two,
the graph semantics give $E=(11,9)$, $R=(4,2)$ and $W=14$. The earlier
20 deliveries counted a forced gate release. The distinction is directly
testable with [the five graphs](../../anchors/scripts/graph_anchors.py).

An equilibrium of queue counts need not imply prompt service of a specific
packet. The model does not assume a queue discipline or random latency.
It treats penalties as fixed and requires each recovery to finish.

## Connected nodes

- Uses [Exact storage before the first loss on a directed graph](saturation.md)
- Uses [What wakes a held queue after interference clears?](../hybrid/recovery.md)
- Enables [Arbitrary partial bursts and changing graphs always settle uniquely](../oracles/early.md)
- Enables [Two runs determine every stable starting state](programs.md)
- Enables [Exactly how much burst traffic can a graph absorb?](distance.md)
- Enables [Five explicit graph instances verified in Lean](graph-cases.md)
- Enables [The gradient returns after arbitrary interruptions](interruptions.md)
- [Research index](../../INDEX.md)
