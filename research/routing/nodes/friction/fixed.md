---
id: "refuted-word"
title: "A fixed source order need not realize a feasible demand"
state: "S3"
track: "oracle"
status: "refuted"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["oracle-multi"]
enables: ["direct-plan", "proof-fixed"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/multisource.py", "command": "python scripts/experiments/multisource.py", "last_exit_code": 0}]}
extension_hooks: []
---

# A fixed source order need not realize a feasible demand

**Refuted claim.** Whenever adaptive source selection suffices, some
fixed source order must also succeed against every legal transfer order.
The [exhaustive check](../../scripts/experiments/multisource.py) separates
the quantifiers. Exits are closed throughout these tests.

At capacities $(2,1,1)$ with unit-gap arcs $0\to1,0\to2$, start empty. Mandatory relaxation admits at most three offers of word 0012. Delaying transfers admits all four. Reordering to 1200 admits all four with mandatory relaxation.

For a stronger obstruction, give sources A, B, C capacity two and three shared receivers AB, BC, CA capacity one. Each source has unit-gap arcs to its two incident receivers. Demand three at each source from empty. Of 1,680 fixed words, 972 succeed with some legal relaxations and none succeeds with all. Consider the last source to receive its second offer. Each earlier source can send its second unit to the receiver shared with that last source. The last source then cannot admit a third unit.

An adaptive strategy gives all three first offers and then A its second. If A fills AB, give B its second, forcing BC, then C its second, forcing CA. If A fills CA, interchange B and C. Now all three third offers fit.

## Connected nodes

- Uses [Independent enumeration of multi-source admissions](../oracles/multi.md)
- Enables [Plan a burst on your own graph](../direct/plan.md)
- Enables [Every prescribed order gets at least half the adaptive optimum](../proofs/fixed-order.md)
- [Research index](../../INDEX.md)
