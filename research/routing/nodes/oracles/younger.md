---
id: "refuted-younger"
title: "Replacing every report by a younger one always helps"
state: "S3"
track: "oracle"
status: "refuted"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["oracle-age"]
enables: []
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_oracle.py", "command": "python scripts/experiments/age_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Replacing every report by a younger one always helps

**False even for optimal decisions with entire report histories.** At the decision instant two measurements have ages $(5,3)$. Replacing their sampling phases gives $(4,2)$ but raises optimal cost from $13/2$ to $9$. The two processes are three slots apart on the same persistent sign chain. The discarded three-slot-old reading of B identified A perfectly.

The [exact history enumeration](../../scripts/experiments/age_oracle.py) checks both phases and their union. Keeping all the readings restores the original optimum. This is consistent with the proved value of extra information. Changing a clock phase can erase a uniquely useful measurement.

## Connected nodes

- Uses [Common walks, discarded samples and correlated exits](age.md)
- [Research index](../../INDEX.md)
