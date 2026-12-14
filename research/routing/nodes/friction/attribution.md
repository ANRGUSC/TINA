---
id: "open-attribution"
title: "Which mechanism explains the field advantage?"
state: "S5"
track: "direct"
status: "conjectural"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["hybrid-network", "proof-feedback", "hybrid-recovery", "proof-work", "proof-one-queue"]
enables: []
refuted_by: []
artifacts: {"lean": [], "python": []}
extension_hooks: []
---

# Which mechanism explains the field advantage?

**Open prediction.** On matched packet traces where outages last beyond
a parent's reaction time and its free capacity, a substantial part of the
pressure rule's advantage will come from avoiding successful first hops
that end in relay drops. The observed reduction in attempts per delivery
could survive even if aggregate failed attempts increase.

The single-buffer comparison excludes a pure waiting explanation under
fixed service and infinite retries. The tandem and two-relay models show
two sufficient mechanisms. The simulator lets them compete with noisy
observations. Aggregate packet counters from different implementations
cannot uniquely select one mechanism.

**What would overturn it?** Log successful first hops, receiver admission,
evictions and unique deliveries. In a two-hop trace with no retransmission
discard or residual work, compare failed attempts and acknowledged relay
drops per delivery. If the latter term is negligible or does not decline,
the prediction about that mechanism fails. If receiver admission precedes
the MAC acknowledgment, the tandem example requires a different transition.
Retry discards, hidden traffic and retained packets must each get separate
counters. A congestion signal can also shorten the time before a sender can
distinguish the outages.

There is no missing Lean lemma that identifies field behavior from the
aggregate data. The [next experiments](../../FRONTIER.md) target the
unmeasured events and carry-over across interference episodes. Keep the
current proved models unchanged as regression cases.

## Connected nodes

- Uses [A paired diamond simulation with feedback on both sides](../hybrid/network.md)
- Uses [Sharp delay thresholds with arbitrary later feedback](../proofs/feedback.md)
- Uses [What wakes a held queue after interference clears?](../hybrid/recovery.md)
- Uses [Why a lower attempt ratio can coexist with more failures](../proofs/attempts.md)
- Uses [Waiting alone cannot lower losses in a single queue](../proofs/one-queue.md)
- [Research index](../../INDEX.md)
