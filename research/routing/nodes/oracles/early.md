---
id: "refuted-early"
title: "Arbitrary partial bursts and changing graphs always settle uniquely"
state: "S3"
track: "oracle"
status: "refuted"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["oracle-graphs", "proof-cycles"]
enables: ["proof-programs"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/graph_oracle.py", "command": "python scripts/experiments/graph_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Arbitrary partial bursts and changing graphs always settle uniquely

The [checker](../../scripts/experiments/graph_oracle.py) records two distinct
failures. On a fork with capacities $(2,1,1)$ and edge penalties one, two
offers from empty can end at $(1,1,0)$ or $(1,0,1)$. Enable only the
first leaf's exit with penalty zero. The sink receives one packet in one
execution and zero in the other. Warming the network first changes this
conclusion.

Switching the internal graph between filling and recovery can also destroy
one-cycle settling. With capacities $(3,3,2)$, source 0, edges $1\to0\to2$
during filling and $2\to0\to1$ during recovery, use unit penalties and an
exit at 2 with penalty one. All legal schedules starting empty produce
successive resting vectors $(2,1,1),(2,2,1),(3,2,1)$. The first change
of graph enables a previously unavailable transfer.

## Connected nodes

- Uses [Independent enumeration of directed graphs and outage sets](graph-checks.md)
- Uses [Every warm burst has the same service limit](../proofs/cycles.md)
- Enables [Two runs determine every stable starting state](../proofs/programs.md)
- [Research index](../../INDEX.md)
