---
id: "proof-age-transfer"
title: "How much does a wrong live probability cost?"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-return-frontier", "proof-multi-graph", "proof-return-rank"]
enables: ["oracle-age-robust", "oracle-age-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_transfer.py", "command": "python scripts/experiments/age_transfer.py", "last_exit_code": 0}]}
extension_hooks: []
---

# How much does a wrong live probability cost?

**Stage 2b scouting.** In 48 tests at a misspecified probability, 24 policies missed their delivery floor. All 24 had been designed for more reliable links than they encountered. Eight of the 48 also paid a positive premium compared with an optimum at the rate they actually delivered. A fixed policy can be very close to the efficient frontier and still miss its target badly.

Use the [certified queue sender](return-frontier.md) with the same graph, number of slots per epoch, hidden redraw clock, independent common live probability and limiting regime. Only the live probability changes between design and deployment. Freeze both action tables and the probability of the startup coin. Use the true probability for the evaluation and for computing a separate certified optimum.

## Results

Source neighborhoods specify which relay each source can use. The first three grids use live probabilities $0.4,0.5,0.6,0.8$. The fourth uses $0.5,0.55,0.6,0.625$. Each row compares every pair of different probabilities on that grid. The final column counts strict losses at matched **delivered** rate.

| Neighborhoods | Slots | Floor | Misses / 12 | Largest shortfall | Largest premium among eligible policies | Inefficient / 12 |
|---|---:|---:|---:|---:|---:|---:|
| $ABCD,ABCD$ | 10 | 1.25 | 6 | 0.625 | 0.066970 | 5 |
| $ABC,ABC$ | 3 | 1 | 6 | 0.500 | 0.052138 | 1 |
| $AB,CD,AC$ | 10 | 1.5 | 6 | 0.750 | 0.027291 | 2 |
| $ABC,ABC$ | 10 | 1.25 | 6 | 0.250 | 0.021511 | 0 |

For the first case the following matrix gives extra attempts per delivery over the optimum meeting the floor. A miss reports the achieved delivery rate instead. Figures are rounded to six decimals.

| Assumed $s$ / actual $s$ | 0.4 | 0.5 | 0.6 | 0.8 |
|---|---:|---:|---:|---:|
| 0.4 | 0 | +0.042000 | +0.066970 | +0.028189 |
| 0.5 | miss, 1.013735 | 0 | +0.020268 | +0.004603 |
| 0.6 | miss, 0.838797 | miss, 1.045654 | 0 | +0.000952 |
| 0.8 | miss, 0.625000 | miss, 0.781250 | miss, 0.937500 | 0 |

At assumed 0.8 the policy uses a maximum matching mixed with silence. Its price at actual 0.4 is optimal at its own output, yet it delivers only half the requested rate. In the other direction, designing at 0.4 and deploying at 0.6 delivers about 1.693303 at price 2.739140. The corresponding optimum at the requested rate costs 2.672170, and the excess at the actual rate is about 0.024393. Both overdelivery and a suboptimal action rule contribute.

## How to reproduce

Run the [transfer experiment](../../scripts/experiments/age_transfer.py) from the routing directory.

```sh
python scripts/experiments/age_transfer.py --detail
```

The 64 rows include 16 on-design controls. Each training and comparison frontier is verified independently of its optimizer using all supporting inequalities, occupation measures and silent returns. To evaluate a frozen table rebuild its finite transition matrix using the deployment law. The same actions remain legal after a silent transition because the reduced state selects the identical schedule. No unexposed bit is inspected. Thus the [physical implementation](multi-graph.md) still realizes the resulting limiting flows, even though its Bellman inequalities need no longer be tight under the new law.

The code solves the average rate and failure equations, checks both equations in every state and checks flow balance separately on every closed class. The initial full scan has the deployment mask law. Average the two tables' **rates and failures**, then take the ratio. The coin remains fixed. An additional deterministic smoke test runs both physical senders for 800 slots per row with redraw probability $1/16$. It checks legality only. Prices in the table come from the exact limiting calculation.

This evidence favors learning the achieved rate or adjusting the mixture before trying to learn the entire table. The grid gives no performance guarantee for other laws, unknown redraw frequencies or adaptive policies.

## Connected nodes

- Uses [When a fifth relay first lowers the price on an asymmetric graph](return-frontier.md)
- Uses [An exact certificate for hidden changes on a matching graph](multi-graph.md)
- Uses [A return theorem through rank five for fair exits](return-rank.md)
- Enables [Which comparisons survive paid signalling, receipts and short runs?](../oracles/age-robust.md)
- Enables [What was checked in the age and feedback cycle](../oracles/age-audit.md)
- [Research index](../../INDEX.md)
