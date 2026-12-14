---
id: "oracle-calendar"
title: "Independent checks of holds, charges and forecast reversals"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-review", "proof-locked"]
enables: ["direct-review", "audit-controller"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/calendar_oracle.py", "command": "python scripts/experiments/calendar_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent checks of holds, charges and forecast reversals

Run [calendar_oracle.py](../../scripts/experiments/calendar_oracle.py). The exact tests use flip probabilities $q\in\{0,1/8,1/4,1/3,1/2\}$ and initial sign $Z_0=0$. The JSON emits costs as rational strings, always in **(switch, stay)** order.

## Hard calendar · 2,550 cases passed

For every $1\le K\le 8$, the search tested all calendars on $K+1$ slots with slot 1 free, including both choices for the final slot. A recursion with full previous-state feedback optimizes physical queue transitions. A separate trajectory enumeration replays an advance script starting on port 0 and toggling at every subsequent free date. Both gave
$$
\min E[\mathrm{drops}]=q^r(1-q)^{K-r},
$$
where $r$ counts free dates among slots 1 through $K$. At $K=5,q=1/4$, dates 1 and 4 give $27/1024$.

Only missing all first $K$ services can cause a drop. For any deterministic active policy there is a unique such bit string. Each locked action requires a stay along that string. A free action can force a flip, the less likely transition. The script forces all $r$ flips.

## Additive loss · 3,043 decisions passed, including 405 ties

The incumbent is 1. At each block start $t$, the controller knows the prefix through $t-d$, chooses a port for $L$ slots, and pays $C$ per change plus one per wrong slot. The search enumerates trajectories, groups errors by observed prefix, and minimizes future costs backward for each incumbent. It checks $d=1,2,3$, every $1\le H=LN\le 10$, and every divisor $L$ of $H$. At each of the 405 profiles it tested the boundary itself and additional nonnegative prices.

Writing $\rho=1-2q$, changing immediately wins below $B=\sum_{j=0}^{H-1}\rho^{d+j}$, ties at $B$, and loses above it. This equals $\rho^d(1-\rho^H)/(1-\rho)$ for $q>0$ and $H$ at $q=0$. At $q=1/2$ the only tie is at zero cost.

## Limits · each modification reverses the optimal decision

| Inputs | Baseline (switch, stay) | Modified (switch, stay) |
|---|---|---|
| $q=1/4,d=2,L=1,N=2,C=7/20$ | Fixed ages (93/80, 19/16) | Ages 2 then 1 (177/160, 35/32) |
| $q=1/4,d=L=1,N=5,C=1/4$ | Fixed reports (7/4, 17/8) | First switch silences later reports (145/64, 17/8) |
| $q=3/4,d=2,H=2,C=3/20$ | One-slot blocks (81/80, 83/80) | Two-slot block (87/80, 17/16) |

In the first row the new tie occurs at $C=1/3$, with both costs $13/12$, while the fixed-age boundary is $3/8$. In the second row, retaining the initial port preserves all scheduled reports regardless of later actions. The last row is outside the persistent regime. Its geometric value $1/8$ fails for one-slot blocks.

## Connected nodes

- Uses [Which future reviews change the decision now?](../proofs/review.md)
- Uses [Exactly when delays and fixed updates force a loss](../proofs/locked.md)
- Enables [Calculate optimal switching with several reporting clocks](../direct/review.md)
- Enables [Independent checks of mixed reporting and reconfiguration](controller-audit.md)
- [Research index](../../INDEX.md)
