---
id: "friction-tree-rate"
title: "A fixed identification delay accounts for combined reports and receipts"
state: "S5"
track: "sea"
status: "refuted"
branch_budget_remaining: 3
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-tree-rate"]
enables: ["oracle-tree-remote", "oracle-tree-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/tree_rate.py", "command": "python scripts/experiments/tree_rate.py", "last_exit_code": 0}]}
extension_hooks: []
---

# A fixed identification delay accounts for combined reports and receipts

**Target 1, rung 7.** At fixed redraw probability, try representing a receipt stream by one extra delay $k$ for identification. With common report age $b$ and receipt delay $a$, this would give the report-only throughput $H(\min\{b,a+k\})$. Even allowing a fractional $k$ calibrated to the exact receipt-only value for this particular network, law, $a$ and $r$, **the formula fails**. Combining the two streams can strictly beat either stream alone.

## Four routes

At each epoch choose one of four unbuffered routes. Exactly one works. It persists with probability $1/2$, otherwise a fresh uniform label replaces it. Start in stationarity. A success delivers one packet, a failure drops it. All controllers know the law. The only feedback streams are full per-route reports and the chosen route's total departures, here a bit. There is no free observation of unused routes outside the report stream, no signalling charge and no queue comparison.

Write $s=t-1$ for the latest date observed by a receipt at decision $t$. Knowing the working label at $s$ gives expected reward $5/8$ at $t$. Guessing wrong costs $1/2$ in conditional expectation. In general $H(b)=1/4+(3/4)2^{-b}$. The optimal rates over long runs are

| Feedback | Probability of a wrong guess at $s$ | Deliveries per epoch |
|---|---:|---:|
| Age-two reports | $3/8$ | $7/16$ |
| Delay-one receipts | $5/16$ | $15/32$ |
| Both | $1/4$ | $1/2$ |
| Age-one reports | $0$ | $5/8$ |

**Receipts alone.** If the last redraw was at $s$, one test and the next guess cover at most two of four equally likely labels. If it was at $s-1$, two tests and a guess cover at most three. These events have probabilities $1/2$ and $1/4$. Even if the sender knew the date it would miss with probability at least $(1/2)(2/4)+(1/4)(1/4)=5/16$. Repeat a success and advance cyclically on a failure. This reaches the bound and never misses after three tests on a frozen mask.

**Together.** On a fresh draw at $s$ the same two-label constraint still applies. Otherwise the report dated $s-1$ gives the right label. Both bounds hold with equality under one rule. Repeat a successful test. After a failure choose the reported label unless it was just tested, in which case choose any other route. A fresh redraw then defeats the guess half the time, giving overall miss probability $1/4$. These are special cases of the [exchangeable calculation](../proofs/tree-rate.md).

## Consequence for effective ages

Calibrating $H(1+k)=15/32$ makes $H(\min\{2,1+k\})=\max\{7/16,15/32\}=15/32$, short by $1/32$. The older stream supplies a fallback precisely when the recent test misses. A fitted age depending on **both** streams could simply invert the achieved value and would need a separate predictive argument.

This finite example is consistent with the [common-clock limiting law](../proofs/age-receipt.md). With four routes and general redraw probability $r$, the extra gain over receipts alone is $r(1-r)^2/4$, vanishing at slow redraw. The proposed exact correction already fails on deterministic on/off routes with one common clock. Independent-clock and noisy-service extensions require additional assumptions.

Run [tree_rate.py](../../scripts/experiments/tree_rate.py) with Python 3. It computes the two receipt values by differencing optimal expected totals at horizons five and four, past startup. It branches on observed receipts and reports without revealing redraws or prescribing the policy. The derivation above justifies the infinite-horizon interpretation.

## Connected nodes

- Uses [When learning from departures costs a square root](../proofs/tree-rate.md)
- Enables [Stress tests for delayed feedback and occupancy histories](../oracles/tree-remote.md)
- Enables [What was checked in the local feedback cycle](../oracles/tree-audit.md)
- [Research index](../../INDEX.md)
