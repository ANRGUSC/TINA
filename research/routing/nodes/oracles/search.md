---
id: "oracle-search"
title: "Independent search over schedules and information sets"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["direct-bypass", "proof-feedback", "proof-pooled", "proof-flips"]
enables: ["refuted-volatility", "proof-order"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/falsify.py", "command": "python scripts/experiments/falsify.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent search over schedules and information sets

[Packet-level enumeration](../../scripts/experiments/falsify.py) constructs
individual arrivals, queues and actions separately from the Lean recursions.
The finite checks below all pass. They establish the tested cases only.

| Search | Coverage |
|---|---|
| All hit, fail and idle words through length 8 | 83,653 word and capacity pairs |
| Bypass delay including no switch through length 24 | 6,196 cases |
| Complementary changing links through length 9 | 486 horizon, capacity and flip settings |
| All stale words through length 10 | 102,400 word, capacity and prior combinations |
| All paired continuations after a blind prefix through length 7 | 333,168 pairs with capacities, each checked at five priors |

The last search permits arbitrary different suffixes in each world. It
recovers the sharp loss floor even when the old policy hedges. The full
blind cases also verify the raw-attempt difference and efficiency threshold.

Two checks catch changes of meaning. At $n=3,K=1,p=1/8$, plans AAA and AAB
cost $49/22$ and $57/23$ when pooling, but $21/8$ and $61/24$ when averaging
the per-world ratios. The ranking reverses. Discarding the relay packet at
the first failed attempt destroys the queue signal, and makes fresh equal
to always A in the same three-packet example. That loss is retry exhaustion,
so it must be separate from tail overflow in further experiments.

## Connected nodes

- Uses [A route change has to beat the next admission](../direct/first-hit.md)
- Uses [Sharp delay thresholds with arbitrary later feedback](../proofs/feedback.md)
- Uses [A second threshold for transmission efficiency](../proofs/pooled.md)
- Uses [A causal switch can chase yesterday’s good link](../proofs/flips.md)
- Enables [Faster changes alone force a local win](volatility.md)
- Enables [The flip threshold survives every finite buffer size](../proofs/general-order.md)
- [Research index](../../INDEX.md)
