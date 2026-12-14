---
id: "oracle-burst"
title: "Independent replay of optimal delayed service"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-ack", "proof-control"]
enables: ["proof-controller-cases", "proof-age-schedule", "causeway-controller", "audit-controller"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/burst_oracle.py", "command": "python scripts/experiments/burst_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent replay of optimal delayed service

Run [burst_oracle.py](../../scripts/experiments/burst_oracle.py) from the experiments directory. Output is deterministic JSON with exact fractions. Both strictness tests passed, with **1,078 cases** across the 196 nondecreasing cutoff profiles for $1\le K\le T\le 6$, $0\le c(t)<t$.

| ACK beats every eligible policy on | Exact condition checked | Strict cases |
|---|---|---:|
| Expected drops, idling allowed | $T\ge K+2$ and some $2\le t<T$ has $c(t)<t-1$ | 667 |
| Pooled attempts per delivery, active throughout | Some $2\le t\le T$ has $c(t)<t-1$ | 1,057 |

The oracle enumerates live-bit paths from $Z_0=0$ with weight $3^{\#\text{stays}}$ and all action strings. It offers before serving, retains failed packets, and charges one attempt per drained packet. For each earlier action string it sums over indistinguishable worlds before optimizing the next action, working backward. Only reported bits are visible remotely. ACK reconstructs the previous bit from the chosen port and its outcome.

With weighted attempts $A$ and deliveries $D$, minimizing drops maximizes $D$. The pooled test minimizes $A D_{\rm ACK}-D A_{\rm ACK}$. To find an optimum ratio, the oracle minimizes $A-rD$ and updates $r=A/D$ until the minimum is zero. Ties favor more deliveries. Random mixtures cannot improve these linear minima. All-idle gives ratio 1 after drain, so the active restriction matters. This finite search checks the stated range only.

## Two small counterexamples

- **Greedy drops fail first at $T=3,K=2$** in increasing horizon, capacity and lexicographic cutoff order. With only $Z_0$, greedy `000` drops on $Z_1Z_2=11$ with probability $3/16$. Optimal `010` drops on $10$ with probability $1/16$.
- **Equal ages can hide useful history.** At $T=5,K=2$ with cutoffs $(0,0,2,2,2)$, observing $Z_2$ from slot 3 gives optimal actions $(0,0,Z_2,1,Z_2)$ and $131/256$ expected drops. Revealing $Z_1$ too lets slot 4 switch to 0 precisely when $(Z_1,Z_2)=(1,0)$, reaching $127/256$.

## Eight slots, capacity two

Period-four reports with (phase, delay) pairs $(0,2),(1,4)$ add $Z_1$ at slot 5 and $Z_4$ at slot 6. With bit $i$ denoting visibility of $Z_i$, chronological sample masks are `1,1,1,1,3,19,19,19`. Prefix masks are `1,1,1,1,3,31,31,31`. Both remote information sets give the same optima here.

| Attaining policy | Expected drops | Pooled attempts per delivery |
|---|---:|---:|
| ACK | 14475/16384 | 149365/116597 |
| Newest bit $(0,0,0,0,Z_1,Z_4,Z_4,Z_4)$ | 31883/16384 | **50983/33063** |
| $(0,0,0,0,1,Z_4,Z_4,Z_4)$ | **30707/16384** | 51631/33455 |

The best delivery count among active policies attaining the pooled minimum still gives $31883/16384$ expected drops. No active remote policy attains both bold entries.

## Connected nodes

- Uses [Three sharp limits on optimal service with a finite buffer](../proofs/ack.md)
- Uses [When a control graph forces a strict queue penalty](../proofs/control.md)
- Enables [Five controller examples on a directed graph](../proofs/controller-cases.md)
- Enables [A mixed-age guarantee on actual packet schedules](../proofs/ages.md)
- Enables [What can an optimal controller recover from old reports?](../../causeways/controller.md)
- Enables [Independent checks of mixed reporting and reconfiguration](controller-audit.md)
- [Research index](../../INDEX.md)
