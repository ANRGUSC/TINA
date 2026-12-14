---
id: "proof-epoch-compare"
title: "For these report ages, the fourth epoch changes the cost ranking"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-horizon", "proof-efficiency"]
enables: ["audit-epochs", "causeway-epochs", "direct-held-support"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/compare_epochs.py", "command": "python scripts/experiments/compare_epochs.py", "last_exit_code": 0}]}
extension_hooks: []
---

# For these report ages, the fourth epoch changes the cost ranking

With report ages $(1,2,3)$ and copy probability $1/2$, one fixed local rule beats the best held program on **all three metrics exactly when $E\ge4$**. The rule uses [recency among empty relays](queue-epochs.md). The statement compares that particular policy against the best held strategy for each metric. Other local policies could trade off deliveries against pooled cost.

The [all-horizon estimates](efficiency.md) already settle delivery and tail rejections at this persistence. For pooled attempts the held optimum does better at $E=1,2,3$. The order reverses at $E=4$ and stays reversed. For 32 epochs or more, the proof grants the held decision maker complete information up through the preceding epoch.

## Ninety-six offers

The [calculator](../../scripts/experiments/compare_epochs.py) gives the following expected counts at $E=32$. The last column divides mean attempts by mean deliveries. Each held row reoptimizes the entire causal program. Values are rounded only for display.

| Policy | Delivered | Tail drops | Setup losses | Attempts | Attempts per delivery |
|---|---:|---:|---:|---:|---:|
| Local recency | **85.04949** | **1.96435** | 8.98616 | 270.59792 | **3.18165** |
| Held, maximize deliveries | 67.79427 | 17.27775 | 10.92797 | 242.45209 | 3.57629 |
| Held, minimize tail drops | 57.60081 | 14.56666 | 23.83253 | 227.00358 | 3.94098 |
| Held, minimize pooled cost | 64.64032 | 21.47497 | 9.88471 | 227.19489 | 3.51476 |

The local rule delivers about 17.26 more packets than the best held delivery program. Its higher total attempt count is consistent with lower attempts per delivery. The best entry in each held column need not come from one feasible policy. Relay rejections are distinct from missed offers during installation.

For a chosen number of epochs and a rational copy probability, run these commands from the research directory.

```sh
python3 scripts/experiments/compare_epochs.py --epochs 32 --copy 1/2
python3 scripts/experiments/compare_epochs.py --epochs 4 --copy 1/2 --exact
```

## Why the solver is exact

Use the [report graph](horizon.md) and its backward weights for three additive statistics. The current hidden masks determine the **actual** current queue vector for each completion. The state projection erases only bits whose effects have disappeared before this epoch starts. The [packet ledger](../sea/epoch.md) counts two successful hops per admission, failures at every slot, and a first hop on a rejection. This prepays the final drain without clearing any queue. Recency uses forward propagation of the priority order, occupied bits, installed route and latest mask. The script checks both delivery values against the independent loss computations.

For any fixed linear combination of the three totals, choose the minimizing command after summing all compatible continuations. Break ties by maximizing deliveries, then minimizing attempts and rejections. To minimize pooled cost, take the ratio $a/b$ of any attainable program and minimize $bT-aY$ in expectation. The minimum is at most zero. At zero this ratio is optimal, since every held policy delivers a positive number of packets. A negative value supplies an attainable strictly smaller ratio. Finitely many deterministic history programs give termination. Private mixtures cannot improve the ratio, which averages component ratios with weights proportional to expected deliveries.

For a separate strict sign check, `half_sweep` optimizes a single linear score for each group of horizons at $p=1/2$. The fractions in the table are separators. Each lies strictly between the two pooled costs at every horizon in its row.

| Epochs | Separating ratio | Lower pooled cost |
|---|---:|---|
| 1 | $13/5$ | Held |
| 2 | $11/4$ | Held |
| 3 | $287/100$ | Held |
| 4 | $59/20$ | Recency |
| 5–7 | $3033/1000$ | Recency |
| 8–31 | $319/100$ | Recency |
| 32 and up | $10/3$ | Recency |

The first six rows use integer comparisons. The last row uses the statewise [induction for every subsequent horizon](efficiency.md). The default calculator run also checks the two-epoch controls at zero and full persistence.

## Connected nodes

- Uses [Exact crossings with delayed reports and carried packets](horizon.md)
- Uses [More deliveries with fewer attempts per delivery](efficiency.md)
- Enables [Independent checks of the all-horizon comparisons](../oracles/epochs-audit.md)
- Enables [When does local routing beat the best held route?](../../causeways/epochs.md)
- Enables [How much an extra held delivery costs](../direct/held-support.md)
- [Research index](../../INDEX.md)
