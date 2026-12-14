---
id: "proof-horizon"
title: "Exact crossings with delayed reports and carried packets"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-segments", "proof-epoch-memory"]
enables: ["proof-tail-epochs", "causeway-epochs", "proof-epoch-compare", "anchor-rare"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/horizon.py", "command": "python scripts/experiments/horizon.py", "last_exit_code": 0}, {"path": "scripts/experiments/epochs_plot.py", "command": "python scripts/experiments/epochs_plot.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Exact crossings with delayed reports and carried packets

These are optimal policies for [the single-crossing theorem](segments.md) with report ages one, two and three epochs and ongoing traffic. A table entry $b$ certifies the strict bracket $b/10^9 < p_E < (b+1)/10^9$. The independent variable in the chart is the **redraw probability** $1-p$, so the held controller wins on the left. In the table $p_E$ is the **copy probability**, so the held controller wins above the bracket.

![The held region shrinks from 5.409 percent redraw probability at two epochs to 0.115 percent at one hundred](../../epochs.svg)

| Epochs $E$ | $b$ | $E(1-p_E)$ to four places |
|---:|---:|---:|
| 2 | 945912357 | 0.1082 |
| 3 | 958331590 | 0.1250 |
| 4 | 969385529 | 0.1225 |
| 5 | 975807914 | 0.1210 |
| 6 | 980004525 | 0.1200 |
| 8 | 985156151 | 0.1188 |
| 10 | 988197570 | 0.1180 |
| 16 | 992690986 | 0.1169 |
| 20 | 994170661 | 0.1166 |
| 32 | 996373340 | 0.1161 |
| 50 | 997685313 | 0.1157 |
| 64 | 998193583 | 0.1156 |
| 100 | 998845481 | 0.1155 |

The last column counts expected redraws on the $E$ boundaries entering traffic, including the initial one. The [limiting constant and finite error bound](../hybrid/bracket.md) now explain this pattern. Eventual monotonicity of $E(1-p_E)$ remains open.

## What the controller can remember

[The exact solver](../../scripts/experiments/horizon.py) computes the held minimum for any positive number of epochs at any rational copy probability. The report process is unaffected by forwarding. There is no additional feedback. Write $z,u,v,x$ for the masks at $t-3,t-2,t-1,t$. The controller knows $z$, the A and B bits of $u$, and the A bit of $v$. The fully known $z$ screens off all earlier reports when predicting newer masks.

Older reports still matter to the data packets. Keep the occupancy $q$ after the fully known epoch, and choices $i,j$ in the two intervening epochs. A missing pre-traffic choice has no effect. Initially A is installed, and all queues are empty. For any completion of $u,v$, apply the [held update](../sea/epoch.md) twice to obtain the current queues. Hence this state determines the loss for each action and the state on each new report. The argument is valid at every history, including those reached after a different earlier command.

There are two useful reductions. If a known exit clears during an intervening epoch, its earlier occupancy is irrelevant. If the controller used that relay during either intervening epoch, it attempted admission there and the original occupancy is again immaterial to the current queue. Removing these bits is safe even when computing a successor. Each bit either ceases to matter as soon as the oldest intervening epoch becomes known, or is still erased by the next intervening epoch. Earlier losses have already been charged. Closing the states under all commands and reports gives 64 initial states, 192 at the second decision and 814 in the remaining closed set. These counts include cells with zero probability at $p=1$. A [second finite representation](epoch-memory.md) also explains why simply discarding old reports can be suboptimal.

## Exact backward computation

For $p=c/(c+r)$ let $K(a,b)=32c\mathbf1_{a=b}+r w(b)$ and $S=32(c+r)$. The hidden triple has unnormalized mass $K(z,u)K(u,v)K(v,x)$ over completions that agree with the three known bits. In a state $s$ let $B_k(s)$ be total loss for $k$ remaining epochs with these weights and all subsequent transitions unnormalized. Set $B_0=0$. For each command $a$, compute the current expected charge numerator $D_a(s)$ by summing over this triple. The recurrence is

$$
 B_k(s)=\min_a\left\{ S^{k-1}D_a(s)+
 \sum_{u,v_{AB},x_A} K(z,u)\,B_{k-1}(s') \right\}.
$$

Here $u,v_{AB},x_A$ run over the eight possible updates. The new state $s'$ has window $(u,v_{AB},x_A)$, advances the known occupancy by applying $i$ to $u$, shifts the actions to $j,a$ and removes irrelevant bits. The factors $K(u,v)K(v,x)$ are already in the child weights. Missing this cancellation would double-count the evidence. Minimizing **after** summing over possible updates prevents use of unseen bits. Summing the initial states with weight $w(z)$ and dividing by $32S^{E+2}$ gives the held minimum. All denominators have been cleared before each minimization.

At these brackets the [recency rule is optimal](queue-epochs.md). The script evaluates its polynomial and independently propagates the ordered queues on physical masks, relabeling each time the priority changes. The held value must exceed both equal queue values at the lower endpoint and fall below both at the upper endpoint. The [full report enumeration](../oracles/epoch-oracle.md) checks five three-epoch values. Neither root uniqueness nor the all-horizon recency claim relies on interpolation.

The default run checks every bracket. Give the script a list of epoch counts to search by bisection. [The chart generator](../../scripts/experiments/epochs_plot.py) checks that rounding either endpoint gives the same printed labels. Its `--write` option regenerates the SVG.

## Connected nodes

- Uses [One crossing at every horizon of at least two epochs](segments.md)
- Uses [A finite controller can need arbitrarily old reports](epoch-memory.md)
- Enables [How often can the held policy catch up?](tail.md)
- Enables [When does local routing beat the best held route?](../../causeways/epochs.md)
- Enables [For these report ages, the fourth epoch changes the cost ranking](compare.md)
- Enables [What one rare redraw can cost](../../anchors/rare.md)
- [Research index](../../INDEX.md)
