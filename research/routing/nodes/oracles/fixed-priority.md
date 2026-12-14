---
id: "refuted-fixed-priority"
title: "The fixed A, B, C order among vacant relays remains optimal"
state: "S3"
track: "oracle"
status: "refuted"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-epochs"]
enables: []
refuted_by: ["oracle-epochs"]
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/epoch_oracle.py", "command": "python scripts/experiments/epoch_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# The fixed A, B, C order among vacant relays remains optimal

With three epochs and independent redraws, the queue-only sender can lower loss by $15/8192$ by waiting once on offer four. See the [trace and polynomial](../../anchors/epochs.md) and [independent exhaustive proof](epoch-oracle.md) of optimality of the revised rule at that parameter. The [calculation](../../scripts/experiments/epoch_oracle.py) minimizes over observation histories, including histories changed by the first deviation.

## Connected nodes

- Uses [What survives a third relay epoch?](../../anchors/epochs.md)
- Refuted by [Nine-offer checks of report memory and queue rules](epoch-oracle.md)
- [Research index](../../INDEX.md)
