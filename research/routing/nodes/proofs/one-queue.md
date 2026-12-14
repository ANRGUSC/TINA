---
id: "proof-one-queue"
title: "Waiting alone cannot lower losses in a single queue"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["anchor-five"]
enables: ["proof-storage", "causeway-routing", "open-attribution"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Waiting.lean", "theorems": ["Waiting.queue_le", "Waiting.drops_exact", "Waiting.drops_le", "Waiting.drops_lt_iff", "Waiting.delivered_exact", "Waiting.drops_gap_le", "Waiting.onlyBad_paths", "Waiting.drained_delivered_exact", "Waiting.onlyBad_rate_lt_iff"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Waiting alone cannot lower losses in a single queue

[Waiting.lean](../../lean/Sea/Waiting.lean) allows arbitrary arrival batches,
initial occupancy, horizons and service budgets. The two runs share an exogenous
up/down trace. Up attempts succeed, down attempts fail without discarding the
packet. The peer attempts as many packets as possible. The other policy can
withhold any portion of the budget on each realized trace.

Admission and service preserve the order $q_{peer}\le q_{wait}$ by induction.
For pre-arrival occupancies $a\le b$ and batch $u$, the excess drops that
slot are exactly

$$\min(b-a, (b+u-K)^+).$$

`Waiting.drops_exact` sums those nonnegative terms. Strict harm requires
some slot with $b>a$ and $b+u>K$. The peer's cumulative delivery advantage
equals the excess drops plus the final backlog difference. After common clean
drain only the excess drops remain. Mistakenly suppressing potentially
successful attempts bounds the loss gap from above.

If the policy withholds only on down slots, `Waiting.onlyBad_paths` gives
the same queue, admission and delivery trajectory. The attempt savings are
exactly those attempts the peer would have made but the waiting budget
excluded. With positive deliveries, one such skip suffices for a strictly
better ratio. This conclusion also holds for a clairvoyant decision to wait.
A shared medium, retry exhaustion, a second buffer or another route changes
the comparison.

## Connected nodes

- Uses [Five paired traces](../../anchors/ANCHORS.md)
- Enables [How much storage can backpressure actually use?](storage.md)
- Enables [When does backpressure win on both metrics?](../../causeways/routing.md)
- Enables [Which mechanism explains the field advantage?](../friction/attribution.md)
- [Research index](../../INDEX.md)
