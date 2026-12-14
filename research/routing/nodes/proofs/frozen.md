---
id: "proof-frozen"
title: "How many offers make a frozen report useful?"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-three"]
enables: ["proof-segments", "proof-visibility", "proof-epoch-entry", "proof-pooled-floor", "proof-rare-special", "proof-rate-special"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Frozen.lean", "theorems": ["Routing.Frozen.held_value", "Routing.Frozen.held_optimum", "Routing.Frozen.queue_lower", "Routing.Frozen.greedy_tail", "Routing.Frozen.greedy_value", "Routing.Frozen.queue_optimum", "Routing.Frozen.frozen_gap", "Routing.Frozen.frozen_ranking"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# How many offers make a frozen report useful?

With all three exits frozen throughout monitoring and traffic, **the held controller loses fewer offers exactly when there are at least four offers**. Two offers tie. With three, the queue-only sender saves $1/32$ of a packet in expectation by fitting one more packet into storage on the all-blocked mask.

At persistence one the reports of ages one, two and three reveal the same mask $X$ before the first command. The queue-only sender sees the installed route and all pre-offer queues, with arbitrary memory. Both begin on A with empty unit buffers. Each change consumes one offer. Service follows admission, including on setup slots. Recovery occurs only after the final offer. The probabilities are $1/32$ each for no live exits and all live exits, and $5/32$ for each remaining mask.

For $E\ge1$ commands of length $L\ge2$, put $N=LE$. The optimal expected losses multiplied by 32 are

$$
32R^*=15+N-\min(3,E),\qquad
32Q^*=\begin{cases}
16 & N=2,3,\\
22 & N=4,5,\\
17+N & N\ge6.
\end{cases}
$$

| Three-slot commands | Held | Queue only | Held savings |
|---:|---:|---:|---:|
| $1$ | $17/32$ | $16/32$ | $-1/32$ |
| $2$ | $19/32$ | $23/32$ | $4/32$ |
| $E\ge3$ | $(3E+12)/32$ | $(3E+17)/32$ | $5/32$ |

## Where the five units come from

The [single-command calculation](../sea/epoch.md) gives the held optimum for each mask. On nonempty masks the only cost is one change if A fails, contributing 15 units of mass. With no live exits the sender fills at most one new buffer per command and can attain this maximum.

For the queue-only rule, first fix any private seed. A blocked installed relay forces a loss within two slots. Changing costs one immediately. Staying leaves the installed relay full, so the next offer is lost. For two or three slots this gives at least one loss whenever A fails, accounting for 16 units.

With at least four slots the first two decisions suffice for a sharper bound.

- Changing immediately costs one on every nonempty mask, already 31 units.
- Staying on A reveals only whether A worked. On all nonempty masks with A blocked, the second observation is identical. The second offer is lost in all of them, accounting for 15 units. Whichever lane the sender installs on that offer, there are at least five units of nonempty masks on which it too is blocked. A further loss is then forced by slot four.
- With every exit blocked, the first four slots cost at least two even if the first decision is a change. After five slots at most three offers can have been saved. The all-blocked contribution for $N\ge4$ is therefore at least $\max(2,N-3)$.

Stay on the installed lane when empty. Otherwise take the first empty buffer in A, B, C order, keeping the installation when all are full. The first five offers suffice to test A, B and C in turn. After that the installed relay is empty and live or all three buffers are full. Further offers cost one only on the all-blocked mask. This rule attains all the bounds above. Independent private randomization averages deterministic costs and cannot improve them.

[Frozen.lean](../../lean/Sea/Frozen.lean) proves the two optima in `held_optimum` and `queue_optimum`. The slotwise proof checks the finite cases up through five offers, then `greedy_tail` handles any remaining length. The lower bound allows every causal queue history rule. Theorems `frozen_gap` and `frozen_ranking` compare the values, using the mass and transition definitions of [Three.lean](../../lean/Sea/Three.lean) and [Epoch.lean](../../lean/Sea/Epoch.lean).

## Connected nodes

- Uses [How much a held controller loses when a mask is redrawn](../sea/three.md)
- Enables [One crossing at every horizon of at least two epochs](segments.md)
- Enables [Which reports are enough to reverse the ranking?](visibility.md)
- Enables [From relay actions to a strict comparison of optimized losses](epoch-entry.md)
- Enables [Five halves is sharp only with at most one delivery](floor.md)
- Enables [How the five redraw checks connect to packet transitions](special.md)
- Enables [From packet transitions to two optimal private coins](rate-special.md)
- [Research index](../../INDEX.md)
