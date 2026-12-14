---
id: "proof-line"
title: "An unbounded gap on a single path"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-distance", "proof-ledger"]
enables: ["hybrid-paths", "causeway-graphs"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/LineCycle.lean", "theorems": ["Pressure.Line.line_service", "Pressure.Line.period"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/LineCost.lean", "theorems": ["Pressure.Line.eager_cost", "Pressure.Line.count_ratios_iff"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/LineSweep.lean", "theorems": ["Pressure.Line.Sweep.failed_eq", "Pressure.Line.Sweep.warm_burst", "Pressure.Line.Sweep.warm_recovery"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/Separation.lean", "theorems": ["Pressure.Line.sweep_cost", "Pressure.Line.simultaneous", "Pressure.Line.thirty_two"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# An unbounded gap on a single path

For any integer factor $m\ge1$, there is a line where pressure beats
eager forwarding by **more than $m$ on both deliveries and attempts per
delivery**. This isolates the effect of receiver overflow. The
forwarding path never changes. Both policies incur every failed exit probe.

Use $L\ge2$ queues of capacity $2L$, all thresholds one, and $n=L^2$ offers.
Each blackout frame has one offer, a forward sweep over the internal
edges and a failed exit opportunity. Each of $n$ recovery frames starts
with a live exit opportunity followed by a reverse sweep. Serial edge
opportunities within a frame allow a packet to travel several hops.
Count all attempts, including failed probes and packets dropped after ACK.

| Policy in a warm period | Delivered | Dropped | Attempts | Attempts per delivery |
|---|---:|---:|---:|---:|
| Pressure | $n$ | $0$ | $(L+1)n$ | $L+1$ |
| Eager, ACK before admission | $2L$ | $n-2L$ | $Ln+2L$ | $L^2/2+1$ |

Pressure starts at $B_i=L-i$, with indices from zero. Each offer restores
every sender in an initial run of tight gradients, leaving a stable vector.
The only stable vector between $B$ and $E_i=2L-i$ with a full source is
$E$. The reverse sweep works by propagating a deficit. After $n$ exits
every queue returns to $B$. Conservation charges $n$ successes on each
internal edge. After the first offer the last queue can probe throughout
the blackout. Eager starts empty, forwards at every opportunity with
a nonempty sender and discards packets acknowledged by a full receiver.
All $n$ packets travel to the last receiver and only $2L$ fit.

The two strict factor inequalities hold together exactly when $L>2m$.
[LineCost.lean](../../lean/Sea/LineCost.lean) proves the arithmetic,
[LineCycle.lean](../../lean/Sea/LineCycle.lean) the warm cycle,
[LineSweep.lean](../../lean/Sea/LineSweep.lean) the finite schedule and
[Separation.lean](../../lean/Causeway/Separation.lean) the joint result
`Pressure.Line.simultaneous`. Pressure actually spends $n-2L$ **more**
attempts in total. The comparator is a specific eager policy. Free
receiver checks or shorter recovery can erase the delivery advantage
in the [packet replays](../hybrid/path-checks.md).

## Connected nodes

- Uses [Exactly how much burst traffic can a graph absorb?](distance.md)
- Uses [Account for every attempt on arbitrary directed walks](ledger.md)
- Enables [Which assumptions make the single-path gap disappear?](../hybrid/path-checks.md)
- Enables [How much traffic fits during an outage?](../../causeways/graphs.md)
- [Research index](../../INDEX.md)
