---
id: "direct-rate-memory"
title: "Are latest queue tests sufficient at every transmission price?"
state: "SD"
track: "direct"
status: "refuted"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-rate", "proof-queue-epochs"]
enables: []
refuted_by: ["oracle-rate"]
artifacts: {"lean": [], "python": []}
extension_hooks: []
---

# Are latest queue tests sufficient at every transmission price?

A possible shortcut is to store only the latest test and date on
each lane, along with current queues, the installed relay and time.
[Two histories](../oracles/rate.md) from the [exact replay](../../scripts/experiments/rate_oracle.py) have identical summaries yet
different uniquely optimal commands at price three. A posterior
over masks retains the missing information. The example addresses
optimal continuation on reachable histories. It makes no claim that
both histories occur under a single optimal policy from startup.

## Connected nodes

- Uses [When can a private coin save attempts?](../../anchors/rate.md)
- Uses [When remembering the last exit test is optimal](../proofs/queue-epochs.md)
- Refuted by [Raising the delivery floor can reverse the cost ranking](../oracles/rate.md)
- [Research index](../../INDEX.md)
