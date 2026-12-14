---
id: "oracle-multi"
title: "Independent enumeration of multi-source admissions"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-admission"]
enables: []
refuted_by: ["refuted-word"]
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/multisource.py", "command": "python scripts/experiments/multisource.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent enumeration of multi-source admissions

Run [multisource.py](../../scripts/experiments/multisource.py) for JSON. All 1,664,814 rank-feasible integer vectors in the test grid are attainable, even with mandatory relaxation and an adversary choosing the transfers, when the source of each next offer may depend on the observed stable state.

The search processes all legal event successors in decreasing mass and, within equal mass, increasing squared norm. Offers increase mass and transfers decrease squared norm. It encodes all possible future count vectors as bits. At unstable states, mandatory relaxation takes the union over transfer choices for possible outcomes, or their intersection for guaranteed outcomes. Rank calculations do not prune the search.

The 1,985 graph runs cover capacities from zero through 7, 5, 3 and 2 for one through four vertices respectively, plus four selected four-vertex examples. Capacities are sorted, and the four-vertex grid also identifies relabelings among equal-capacity vertices. Ineffective arcs are omitted. Across 102,134 occupancies and 62,649 stable starts the search checks all 626,808 priority orders, including every maximal within-phase schedule.

## Connected nodes

- Uses [Exact admission against arbitrary legal transfer choices](../proofs/admission.md)
- Refuted by [A fixed source order need not realize a feasible demand](../friction/fixed.md)
- [Research index](../../INDEX.md)
