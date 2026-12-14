---
id: "oracle-epochs"
title: "Nine-offer checks of report memory and queue rules"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-epochs", "sea-epoch", "refuted-fixed-priority", "refuted-short-memory"]
enables: ["proof-queue-epochs", "proof-epoch-memory", "audit-epochs"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/epoch_oracle.py", "command": "python scripts/experiments/epoch_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Nine-offer checks of report memory and queue rules

With nine offers, the latest bit from each relay can lose useful information even when the controller remembers its entire route history. The queue rule that minimized drops with six offers can also lose optimality. Both failures occur on the [same three-relay graph](../direct/relay-hold.md) with three traffic epochs instead of two.

## Independent enumeration

[epoch_oracle.py](../../scripts/experiments/epoch_oracle.py) enumerates all $8^6$ mask histories from epoch $-3$ through epoch $2$. It replays packet IDs for all $8^3$ traffic words and $3^3$ held route triples. Each change loses an offer. Admission precedes service and even a setup slot serves all residents. Recovery delivers the final residents.

For $p<1$, each of the $4{,}096$ complete report histories collects 64 positive-weight worlds. At $p=1$ only eight histories occur, each in one world. After summing the losses of each route triple within a history, the script minimizes the last action, adds across possible updates and repeats. All earlier reports and actions remain distinct. The held controller receives no feedback from service.

The queue-only search starts from the stationary traffic law, checked against the marginal of the full enumeration. At each slot it tries every route and partitions compatible traffic words by the resulting three-bit queue vector. It keeps each observation path separate. On the final offer staying is always optimal, since a switch certainly loses that offer. Both searches minimize expected setup losses plus relay rejections.

| Copy probability | Held optimum $R^*$ | Queue-only optimum $Q^*$ |
|---:|---:|---:|
| $0$ | $115/32$ | $1843/1024$ |
| $1/2$ | $2856989471/1073741824$ | $42711/32768$ |
| $9/10$ | $3755816341743/3355443200000$ | $745559/819200$ |
| $31/32$ | $905716053274091/1125899906842624$ | $7071351/8388608$ |
| $1$ | $21/32$ | $13/16$ |

These values check both sides of a ranking change. They do not establish its uniqueness.

## One old bit changes the final route

Take $p=1/2$. The initial string `001000` records ABC at $-3$, AB at $-2$ and A at $-1$. Each update lists the newly arriving A, B, C bits in that order. The two histories differ only in A's report about epoch 0.

Each row gives **excess expected drops multiplied by $2^{30}$**, including the probability of reaching that report history. Earlier actions are fixed as shown and all later actions are optimized. Zero marks an optimal action.

| Report history | Past routes | A | B | C |
|---|---|---:|---:|---:|
| `001000` | None | 22362235 | 40775135 | 0 |
| `001000 000` | C | 0 | 57380 | 352875 |
| `001000 100` | C | 0 | 285760 | 395200 |
| `001000 000 001` | CA | 106075 | 28175 | 0 |
| `001000 100 001` | CA | 8500 | 0 | 1125 |

Both histories force C then A. The latest reports are now `001` in both, yet one history requires C and the other B. Any deterministic policy using just the latest report from each relay and its route history at the last decision loses at least $1125/2^{30}$ extra packets in expectation. An earlier deviation to encode the missing bit already costs more. Conditioning on private randomness extends the same bound to randomized policies.

## A queue rule can benefit from staying on a full relay

Let $g$ select a least occupied relay, staying on ties and then preferring A, B, C. Define $h$ to make just one exception. At offer four, if A and B are full and C empty, stay on B. This situation occurs when A and B were both closed in epoch 0, with probability $3/16$. The first three routes were A, B, B. Moving to C would lose the fourth offer to setup. Staying also loses that offer, but a newly working B will drain before the next choice.

At $p=0$, $g$ loses $14759/8192$ offers in expectation. The exception saves $15/8192$ and reaches $Q^*$. For any fixed queue rule there are just two traffic transitions, so the difference of the two losses has degree at most two. The exact replays at $0,1/2,1$ determine it throughout the interval.

$$
D_g-D_h=\frac{15-1310p+15p^2}{8192}.
$$

The exception helps precisely below $(131-16\sqrt{67})/3$ on $[0,1]$. This compares two fixed rules. The independent search checks global queue optimality only at the five displayed probabilities.

## Connected nodes

- Uses [What survives a third relay epoch?](../../anchors/epochs.md)
- Uses [What one held relay command costs](../sea/epoch.md)
- Uses [The fixed A, B, C order among vacant relays remains optimal](fixed-priority.md)
- Uses [Latest reports plus previous commands always suffice](short-memory.md)
- Enables [When remembering the last exit test is optimal](../proofs/queue-epochs.md)
- Enables [A finite controller can need arbitrarily old reports](../proofs/epoch-memory.md)
- Enables [Independent checks of the all-horizon comparisons](epochs-audit.md)
- [Research index](../../INDEX.md)
