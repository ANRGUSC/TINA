---
id: "proof-saturation"
title: "Exact storage before the first loss on a directed graph"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["sea-pressure"]
enables: ["proof-cycles", "proof-walks", "proof-rank"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Saturation.lean", "theorems": ["Pressure.Fill.mass_eq", "Pressure.burst_exists", "Pressure.peak_exists", "Pressure.base_exists", "Pressure.Peak.unique", "Pressure.Base.unique", "Pressure.Peak.saturated", "Pressure.Peak.burst", "Pressure.Peak.overflow", "Pressure.Base.recovery"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Exact storage before the first loss on a directed graph

Use $x\vee e$ for coordinatewise maximum and $x\wedge b$ for minimum.
Write $|x|$ for the number of packets in all queues.

Start at any valid, internally stable vector $x$. Close all exits.
Offer $n$ packets at $s$. Interleave successful internal moves and
accepted offers in any order. Refuse only at a full source with no
legal internal transfer. Finish the internal transfers. Refused offers
then have no further effect. This permits multiple offers without
relaxation if there is space. It excludes an early refusal when service
elsewhere could still make space.

Let $E$ be the least internally stable vector with source full, and let
$B$ be the greatest stable vector when exits are enabled. Both exist.
From empty, offer more than the sum of all capacities. A refusal occurs
and the final state is below every candidate for $E$ by the upper bound.
Starting at all capacities and opening the exits gives the dual construction
for $B$. Uniqueness follows by antisymmetry.

For start $x$, define $H=|x\vee E|-|x|$. Every allowed schedule admits
$\min(n,H)$ and drops $(n-H)^+$. Its final state is $x\vee E$ **iff**
$n\ge H$. The proof traps the trajectory above $x$ and below the
internally stable vector $x\vee E$. At saturation the state dominates
$E$ by minimality, so it equals the upper bound. Before saturation,
conservation fixes the packet count even when individual locations differ.

Now suspend arrivals and open the exits. From any internally stable
state $y$, the final state is exactly $y\wedge B$. The trajectory stays
below $y$ and above $y\wedge B$, which is live-stable. Every terminal
state is at most $B$. The number of deliveries is $|y|-|y\wedge B|$.

[Pressure.lean](../../lean/Sea/Pressure.lean) defines the relations.
[Profiles.lean](../../lean/Sea/Profiles.lean) states the extremal properties.
The main results in [Saturation.lean](../../lean/Sea/Saturation.lean) are
`Pressure.peak_exists`, `base_exists`, `Peak.burst`, `Peak.overflow` and
`Base.recovery`. Existence of an actual burst is `burst_exists`.

## Connected nodes

- Uses [Legal transfers and equilibrium bounds](../sea/pressure.md)
- Enables [Every warm burst has the same service limit](cycles.md)
- Enables [Two directed walks certify the storage at a vertex](walks.md)
- Enables [Usable storage is a coverage function of the sources](rank.md)
- [Research index](../../INDEX.md)
