---
id: "proof-programs"
title: "Two runs determine every stable starting state"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-cycles", "oracle-graphs", "refuted-early"]
enables: []
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Program.lean", "theorems": ["Pressure.Action.exact", "Pressure.Program.ready", "Pressure.Program.exact", "Pressure.Program.clamp", "Pressure.Program.idempotent", "Pressure.Program.repeat_once", "Pressure.Program.two_probes"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/graph_oracle.py", "command": "python scripts/experiments/graph_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Two runs determine every stable starting state

Fix the internal graph, all capacities and the internal penalties.
Choose **any finite sequence** of the following operations.

* Fill from a selected source until it is full and no transfer is possible.
* Enable a chosen set of exits with chosen penalties, stop arrivals and
  run to rest. The choice can change at every operation.

Start with any valid, internally stable $x$. Each load acts as $x\vee E_s$.
Each recovery acts as $x\wedge B$ for its own exit profile. Human or
random choices of transfer order are permitted. Each operation ends
in a valid, internally stable state, so these functions compose.

Write $F$ for the whole sequence. For any vertex $v$,

$$F(x)_v=\min\{F(C)_v,\max\{x_v,F(0)_v\}\}.$$

It suffices to run the sequence once from empty and once from every
queue full. An arbitrary stable input is clipped to the resulting interval
at each coordinate. Induct on the operations. Appending one max or min
updates the two endpoints and preserves the formula. The output already
lies inside its interval, hence **$F(F(x))=F(x)$**. This equality holds for
every legal pair of executions, including different schedules on the
second run. Changing the order of the operations can still change the map.

In [Program.lean](../../lean/Sea/Program.lean), `Action.exact` and
`Program.exact` prove both existence and agreement with the formulas.
The main results are `Pressure.Program.two_probes` and
`Pressure.Program.repeat_once`. These are statements about boundary
occupancies. An idempotent occupancy map may deliver a fresh batch every
period. Time, transmitted packet identities, and number of detours are
outside the conclusion.

The [independent finite check](../../scripts/experiments/graph_oracle.py)
found 205,185 distinct maps summed across graphs. The changing-graph
counterexample shows why the shared internal graph matters.

## Connected nodes

- Uses [Every warm burst has the same service limit](cycles.md)
- Uses [Independent enumeration of directed graphs and outage sets](../oracles/graph-checks.md)
- Uses [Arbitrary partial bursts and changing graphs always settle uniquely](../oracles/early.md)
- [Research index](../../INDEX.md)
