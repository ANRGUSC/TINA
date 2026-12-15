---
id: "friction-tree-cross"
title: "Equal means and coherence fix both winners"
state: "S5"
track: "sea"
status: "refuted"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-tree-cross"]
enables: ["oracle-tree-oracle", "oracle-tree-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/tree_cross.py", "command": "python scripts/experiments/tree_cross.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Equal means and coherence fix both winners

**Target 3, rung 5. Refuted claim.** The ordering on both rate and transmissions per delivery is determined by the mean link reliabilities, the coherence times, the observation windows and the broadcast schedule. Even knowing the entire **normalized autocorrelation** of each latent link probability does not suffice.

Keep the [seven-frame diamond](../proofs/tree-cross.md) with independent clocks. Both senders receive immediate acknowledgements on the chosen edges only. Two real relay turns go to delayed, lossy broadcasts, one from each relay. The local queue sender learns backlogs there and nowhere else. The cap is three attempts per hop. Keep the offered burst, all buffer limits, delays, switching margin, estimator choices and prices identical. Change only the probability pair of $AD$ from $(1/20,19/20)$ to $(9/20,11/20)$. The stationary mean is still $1/2$ and the correlation of the underlying probability at lag $j$ is still $(1-r)^j$. The variance changes. A failure now says much less about the next attempt.

With the lower contrast, **the queue sender wins on both metrics for every $0\le r\le1$**. The tree still has lower mean delay among deliveries. The same [exact evaluator](../../scripts/experiments/tree_cross.py) integrates the original decision leaves under the new probabilities. All Bernstein coefficients of the three comparisons in their original order are respectively below $-0.35$, below $-6.9$ and above $3.6$. The Bernstein basis is nonnegative and sums to one, proving the signs throughout. At $r=1/5$ the high-contrast case gives the opposite rate and price ordering. All four links remain lossy. No age conversion or change in radio access was made.

The timing of interference is therefore only one input to a threshold. Its severity can erase both roots. This is a finite example with a fixed failure sample. The [retained-counter experiment](../oracles/tree-sweep.md) also shows why the observation horizon matters. Neither comparison attributes a particular latent variance to the [published deployments](../oracles/tree-literature.md).

## Connected nodes

- Uses [Delivery and radio price switch at different coherence times](../proofs/tree-cross.md)
- Enables [Independent checks on local feedback and the crossover](../oracles/tree-oracle.md)
- Enables [What was checked in the local feedback cycle](../oracles/tree-audit.md)
- [Research index](../../INDEX.md)
