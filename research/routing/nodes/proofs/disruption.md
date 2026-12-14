---
id: "proof-disruption"
title: "When reconfiguration consumes a service slot"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-locked", "proof-delegation"]
enables: ["direct-relay-hold", "causeway-controller"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Disruption.lean", "theorems": ["Forecast.Disruption.drops_strict", "Forecast.Disruption.rule", "Forecast.Disruption.lower", "Forecast.Disruption.realizes", "Forecast.Disruption.optimum", "Forecast.Disruption.fixed_mass", "Forecast.Disruption.fixed_iff", "Forecast.Disruption.example_totals"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# When reconfiguration consumes a service slot

Even a controller that knows the previous true link state can lose packets while changing routes. Whether it should ever change depends on how persistent the channel is.

The first port is free to select. Keeping the installed port makes one transmission attempt. Requesting a different port spends the slot installing it, with **no data attempt**. The new port is available next slot. A fresh observation reports the true working port after every slot, including an installation. This is stronger than ACK feedback alone. Count one arrival before service per slot, reject arrivals to a full queue of capacity $K$, then drain the remaining packets reliably. Only data attempts count toward pooled cost. There is exactly one working port, initially known. Its independent stay and flip weights are $s$ and $f$.

For $0<f<s$ and $T\ge\max(3,K+1)$, **every such controller loses strictly more packets in expectation than the local ACK rule with free switching**. Along the positive-probability history of successive flips, the free rule alternates ports and misses each time. A controller paying for installation cannot make both of its first two transmissions on those alternating ports. At its first deviation every earlier opportunity has missed, so there is still a chance the extra miss matters for overflow. [Disruption.lean](../../lean/Sea/Disruption.lean) proves this in `Forecast.Disruption.drops_strict`.

## Exactly when should a route change?

At $T=K+1$, a drop occurs exactly when the first $K$ opportunities all miss. At most one packet drops. With $r$ relevant opportunities remaining and no hits yet, let $A_r$ and $B_r$ be the minimum all-miss masses when the installed port respectively agrees or disagrees with the last observation. Then

$$A_0=B_0=1,\qquad A_{r+1}=f B_r,\qquad
B_{r+1}=\min\{sB_r,\ sA_r+fB_r\}.$$

In the mismatched state, keeping the port continues the all-miss path only on a stay. A change always consumes this slot. The new port matches the next observed identity on a stay and differs on a flip. These are the two terms in the minimum.

The exact minimum expected drop count is $f B_{K-1}/(s+f)^K$. Keeping the initially working port gives $f s^{K-1}/(s+f)^K$. For $0<f\le s$, **the fixed port is optimal exactly when $K\le2$ or $s\le2f$**. With stronger persistence and a larger buffer, request the latest identity while at least two relevant opportunities remain. Hold the installed route on the final relevant opportunity. This policy minimizes drops. The final service has no effect on admission. The proofs are `rule`, `optimum`, `fixed_mass` and `fixed_iff`.

## Attempts per delivery can go the other way

For $s=3$, $f=1$, $K=3$ and $T=4$, the exact totals below use common mass $4^4=256$. Divide each count by 256 for its expectation. The last column divides pooled attempts by pooled deliveries.

| Policy | Drops | Deliveries | Attempts | Attempts per delivery |
|---|---:|---:|---:|---:|
| Free local ACK | 4 | 1,020 | 1,276 | 1.251 |
| Minimize drops with paid installation, then stay | 24 | 1,000 | 1,320 | 1.320 |
| Keep the initial port | 36 | 988 | 1,380 | 1.397 |
| Request the latest identity every slot, paying for each change | 28 | 996 | 1,204 | 1.209 |

The last rule loses more packets than free ACK yet uses fewer attempts per delivery. Installations suppress attempts. Charging control traffic or energy for changes would require a different cost calculation. The certificate `example_totals` checks the counts and strict ratio comparison.

## Connected nodes

- Uses [Exactly when delays and fixed updates force a loss](locked.md)
- Uses [What can one installed program do with an ACK?](programs-feedback.md)
- Enables [A change in the ranking on three relay paths](../direct/relay-hold.md)
- Enables [What can an optimal controller recover from old reports?](../../causeways/controller.md)
- [Research index](../../INDEX.md)
