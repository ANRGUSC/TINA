---
id: "hybrid-standby"
title: "Why waiting on C minimizes the mean cost of leaving a dead mask"
state: "S6"
track: "hybrid"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-three", "sea-epoch", "oracle-rare"]
enables: ["proof-rare-held", "proof-rare-special", "proof-stability", "oracle-rare-audit"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Hybrid/RareStandby.lean", "theorems": ["Routing.RareStandby.independent", "Routing.RareStandby.terminal_queues", "Routing.RareStandby.terminal_live", "Routing.RareStandby.common", "Routing.RareStandby.physical", "Routing.RareStandby.prices", "Routing.RareStandby.range_h", "Routing.RareStandby.edge", "Routing.RareStandby.telescope", "Routing.RareStandby.arbitrary", "Routing.RareStandby.cycle", "Routing.RareStandby.only_C", "Routing.RareStandby.all_C", "Routing.RareStandby.weighted_bound"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/rare_held.py", "command": "python scripts/experiments/rare_held.py", "last_exit_code": 0}]}
extension_hooks: ["H54"]
---

# Why waiting on C minimizes the mean cost of leaving a dead mask

When all exits are dead and all three queues are full, every command
loses three offers. The route selected during this wait still matters
when a redraw occurs. **Waiting on C gives the minimum periodic mean
of $102/32$ centered drops per isolated redraw** under the response
below. The best individual three-letter word, ABC, costs only $91/32$.
A controller that has yet to detect a redraw must choose commands for
overlapping windows.

## What one window costs

Use the [three-relay law](../sea/three.md), report ages $(1,2,3)$ and
the [three-slot packet update](../sea/epoch.md). Fix any sequence of
commands on the history that continues to report no live exits. Let
$X,Y,Z$ be three consecutive letters starting at a hypothetical redraw.
Hold the new mask for at least four epochs. Count the drops in those
epochs, subtracting three per all-dead epoch. The new mask is drawn
from the original law, including the possibility of mask 0 again.

| Epoch since redraw | Available new bits | Command |
|---:|:---|:---|
| 0 | None | $X$ |
| 1 | A | A if live, otherwise $Y$ |
| 2 | A, B | First live among A, B, otherwise $Z$ |
| 3 | A, B, C | First live among A, B, C, otherwise $Z$ |

The last command on another dead mask is arbitrary. All commands then
have zero centered cost. If a live bit appears, keep the first live
route from that point on. Every window ends with the failed queues
full, the working queues empty and the same first live route installed
when one exists. A future value depending on the mask, queues and
live installation therefore adds the same amount to each word. This
comparison prescribes the response after detection.

Write $C(XYZ)$ for the weighted sum of centered losses, with total
weight 32. These are all 27 entries from the slot dynamics.

| $XY$ | Append A | Append B | Append C |
|:---|---:|---:|---:|
| AA | 136 | 136 | 121 |
| AB | 106 | 106 | 91 |
| AC | 116 | 116 | 96 |
| BA | 152 | 152 | 137 |
| BB | 112 | 112 | 97 |
| BC | 132 | 132 | 112 |
| CA | 152 | 152 | 137 |
| CB | 122 | 122 | 107 |
| CC | 122 | 122 | 102 |

For example, CCC gives losses $(0,4,7,4,1,2,2,2)$ in mask order
$0,\ldots,7$. On mask 2 the first two C commands lose three each,
then the B report triggers one paid change. On mask 4 the first C
command loses its first offer and C then stays clear. The mask
weights $(1,5,5,5,5,5,5,1)$ give $102$.

## Overlap forces the long-run cost

Set $h(BC)=-11$, $h(CC)=-6$ and $h=0$ on the other seven pairs.
Every row and column of the table satisfies
$$
 C(XYZ)-102\ge h(YZ)-h(XY)+4\mathbf1_{Z\ne C}.
$$
Let $s_0$ be the first pair of a word, $s_j$ its pair after appending
$j$ letters and $C_j$ the price of the window ending with the $j$th
append. If $m$ of the $n$ appended letters differ from C, then
$$
 \sum_{j=1}^{n} C_j\ge 102n+h(s_n)-h(s_0)+4m
 \ge 102n-11+4m .
$$
The two boundary terms cancel on a cycle. Equality at mean 102 forces
every appended letter to be C, and the CC loop attains equality at
every length. The same limit lower bound holds for arbitrary long
words, with at most $11/(32n)$ advantage in average drops from the
endpoints.

For decreasing nonnegative weights $b\ge w_1\ge\cdots\ge w_n$,
summing with the nonnegative shifted potential $11+h$ gives
$$
 \sum_{j=1}^{n} w_j C_j
 \ge 102\sum_{j=1}^{n}w_j-b(11+h(s_0)).
$$
In particular the geometric weights $r(1-r)^{j-1}$ for the first
redraw date allow a saving of at most $11r/32$ drops over waiting on C.
Each summand
prices one possible date of an isolated redraw. Adding these prices
to model a second redraw during the response would require another
argument.

[RareStandby.lean](../../lean/Hybrid/RareStandby.lean) proves the
physical twelve-slot identity for every incoming installation, the
common terminal state after ignoring installation on a full dead
mask, the table, and all finite inequalities above. For rational
weights, clear a common denominator before using `weighted_bound`.

The [isolated-event enumeration](../../scripts/experiments/rare_held.py)
also checks each word and tests alternatives after a changed report.

## Connected nodes

- Uses [How much a held controller loses when a mask is redrawn](../sea/three.md)
- Uses [What one held relay command costs](../sea/epoch.md)
- Uses [Finite brackets through 1,600 epochs and a hidden-date test](../oracles/rare.md)
- Enables [An optimal response to isolated redraws at ages one, two and three](../proofs/rare-held.md)
- Enables [How the five redraw checks connect to packet transitions](../proofs/special.md)
- Enables [The held route wins more often even when recency loses fewer offers](../proofs/stability.md)
- Enables [Independent replay and proof boundaries for the fifth cycle](../oracles/rare-audit.md)
- [Research index](../../INDEX.md)
