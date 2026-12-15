---
id: "friction-age-product"
title: "Independent fresh links always give a product of path posteriors"
state: "S3"
track: "oracle"
status: "refuted"
branch_budget_remaining: 1
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-age-series"]
enables: ["oracle-age-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_series.py", "command": "python scripts/experiments/age_series.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent fresh links always give a product of path posteriors

**Refuted at Target 1, rung 3, on a common redraw clock.** Take two fair, independent bits on each redraw. Observe both live at the same date. With probability $1/2$ there was no redraw since, otherwise the latest sample is fresh. In sixteenths the four posterior masses in order $00,01,10,11$ are $2,2,2,10$. Thus the probability of a working path is $5/8$. Each link's posterior is $3/4$, giving a product of $9/16$.

A common random age of the latest draw is enough to induce dependence. The [series calculation](../proofs/age-series.md) gives the correct mixture, the product law for independent link processes and an example where the full history changes the best route. [Exact replay](../../scripts/experiments/age_series.py) also compares a path that must work in a slot with a physical store that can wait through a redraw. This change of abstraction costs one revision on C. Replacing fixed paths by finite cycles to allow switching at a shared store costs another, leaving one.

## Connected nodes

- Uses [When do link ages combine along a route?](../proofs/age-series.md)
- Enables [What was checked in the age and feedback cycle](../oracles/age-audit.md)
- [Research index](../../INDEX.md)
