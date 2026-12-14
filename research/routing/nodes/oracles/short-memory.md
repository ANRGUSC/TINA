---
id: "refuted-short-memory"
title: "Latest reports plus previous commands always suffice"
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

# Latest reports plus previous commands always suffice

At $p=1/2$ the optimal first two commands on two positive-probability histories are C and A. They see identical latest reports. Their unique last commands are C and B. The [complete histories and regret margins](epoch-oracle.md) rule out using a suboptimal earlier command as free memory. See the [enumeration](../../scripts/experiments/epoch_oracle.py).

## Connected nodes

- Uses [What survives a third relay epoch?](../../anchors/epochs.md)
- Refuted by [Nine-offer checks of report memory and queue rules](epoch-oracle.md)
- [Research index](../../INDEX.md)
