---
id: "proof-rare-special"
title: "How the five redraw checks connect to packet transitions"
state: "S7"
track: "hybrid"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-rare", "proof-frozen", "proof-rare-local", "proof-queue-epochs", "hybrid-standby"]
enables: ["causeway-rare"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/Rare.lean", "theorems": ["Routing.Rare.frozen_gap", "Routing.Rare.repeated_dead", "Routing.Rare.standby", "Routing.Rare.conditional_values", "Routing.Rare.mixed_minimum", "Routing.Rare.unit_minimum", "Routing.Rare.conditional_gaps", "Routing.Rare.exact_queue", "Routing.Rare.signed_controls"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "anchors/scripts/rare_anchors.py", "command": "python anchors/scripts/rare_anchors.py", "last_exit_code": 0}]}
extension_hooks: []
---

# How the five redraw checks connect to packet transitions

[Rare.lean](../../lean/Causeway/Rare.lean) specializes the routing
lemmas to the [five numerical controls](../../anchors/rare.md).
A held command invokes the [proved three-slot transition](../sea/epoch.md).
The queue rule responds to each pre-offer occupancy, including within
an epoch. Every number below counts lost offers. Report ages are
$(1,2,3)$ except in the unit-age control.

| Check | Lean result | Interpretation |
|---|---|---|
| Frozen masks | `frozen_gap` | For every $E\ge3$, optimal losses times 32 are $12+3E$ and $17+3E$. |
| Two dead segments | `repeated_dead` | Holding ABC twice gives cumulative drops $0,2,4,6,9,12,15$. All queues stay full through the second segment. |
| A fails after a live run | `conditional_values`, `mixed_minimum` | Conditional on A failing and two copies, held costs at least $61/16$ and recency costs $26/16$. |
| All reports one epoch old | `unit_minimum`, `conditional_gaps` | With the same first command, held costs $51/16$ at optimum. The gap falls from $35/16$ to $25/16$. |
| $1-p=1/(8E)$ | `exact_queue`, `signed_controls` | The exact queue recurrence and two supplied held fractions give opposite signs at three and four epochs. |

The first result instantiates the [frozen optima](frozen.md).
The second also tests the first command after a dead run. If only A
becomes live, holding A loses one and holding C loses three, whatever
was installed. The [standby calculation](../hybrid/standby.md) explains
why the cheapest three-letter response cannot be repeated at every
potential redraw date.

## Which choices are compared

For the two conditional checks start empty on A with recency order
A, B, C. Fix the first held command at A. The remaining commands
have no terminal charge. On the four masks with A failed, the original
weights sum to 16. With mixed ages the second action is common and
the last action is a function of the newly visible B bit. This gives
$3^3=27$ maps. Lean checks them all. At unit ages both later commands
can depend on the entire mask. The proof minimizes separately on
each of the four masks, then sums the lower bounds. Both minima
have explicit witnesses. The queue entry evaluates recency on the
same masks.

## Scope of the sign checks

The last tests restore $3E/32$ to the [centered queue recurrence](rare-local.md).
The [queue optimality range](queue-epochs.md) covers both copy
probabilities. The held values come from the independent exact
[report-history enumeration](../../anchors/scripts/rare_anchors.py).

| $E$ | Held value supplied | Queue value computed | Held minus queue |
|---:|---:|---:|---:|
| 3 | $75979914524681/89060441849856$ | $16102364/18874368$ | $-571426807/89060441849856$ |
| 4 | $550935909766463093/576460752303423488$ | $32728405900/34359738368$ | $1844374646488693/576460752303423488$ |

Lean derives the queue numerators and denominators, scales them to
the supplied denominators, and checks both subtractions. The held
minimization at these two interior probabilities is checked in
Python. These two comparisons alone give no asymptotic conclusion.

## Connected nodes

- Uses [What one rare redraw can cost](../../anchors/rare.md)
- Uses [How many offers make a frozen report useful?](frozen.md)
- Uses [Exact queue loss and its limit under rare redraws](rare-local.md)
- Uses [When remembering the last exit test is optimal](queue-epochs.md)
- Uses [Why waiting on C minimizes the mean cost of leaving a dead mask](../hybrid/standby.md)
- Enables [When can a local sender lose more often and still deliver more?](../../causeways/rare.md)
- [Research index](../../INDEX.md)
