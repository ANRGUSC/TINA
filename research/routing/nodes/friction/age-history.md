---
id: "friction-age-history"
title: "The complete-history optimum is convex in the deterministic survival factors"
state: "S3"
track: "oracle"
status: "refuted"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-age-structure"]
enables: ["oracle-age-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_structure.py", "command": "python scripts/experiments/age_structure.py", "last_exit_code": 0}]}
extension_hooks: []
---

# The complete-history optimum is convex in the deterministic survival factors

**Refuted at Target 1, rung 2.** The convexity proof for a single vector of latest reports cannot be applied after conditioning on **all** delayed reports. In the conflict star give the centre survival $t\in[1/3,1/2]$, both leaves survival $1/4$, and take independent bits of parameter $1/3$ at each common redraw. The [calculation](../proofs/age-structure.md) yields a positive multiple of $2t^{1/3}-t^{-2/3}$ plus a constant. Its second derivative is strictly negative. At $t<1/2$ remembering visible changes also strictly improves the choice.

The maximum over actions remains convex and piecewise affine in posterior probabilities. A common redraw gives a distribution of these probabilities that changes with the ages. Separating the two quantities costs one revision on A, leaving two. The [exact checks](../../scripts/experiments/age_structure.py) include three rational points of this slice.

## Connected nodes

- Uses [When dated reports determine capacity](../proofs/age-structure.md)
- Enables [What was checked in the age and feedback cycle](../oracles/age-audit.md)
- [Research index](../../INDEX.md)
