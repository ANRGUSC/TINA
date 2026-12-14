---
id: "proof-interruptions"
title: "The gradient returns after arbitrary interruptions"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-cycles", "hybrid-recovery"]
enables: ["proof-geometry", "proof-fixed"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Interruptions.lean", "theorems": ["Pressure.Interruptions.Restriction.legal", "Pressure.Interruptions.Window.concat", "Pressure.Interruptions.Window.prefix", "Pressure.Interruptions.Window.recover", "Pressure.Interruptions.Window.fromBase", "Pressure.Interruptions.Window.complete"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# The gradient returns after arbitrary interruptions

Start at the greatest stable state $B$ with the normal exits open.
Take any finite sequence of accepted arrivals with room, legal internal
transfers, legal exits and pauses. Service may disable internal edges,
turn exits on or off, and increase penalties. Each successful transition
must still satisfy the normal rule on the current queues. The last step
may leave the system internally unstable.

After arrivals stop, restore normal service and let the system settle.
Every complete recovery returns to $B$. Departures during the
interruption plus recovery equal all accepted arrivals. Indeed each move
preserves the lower bound $B$, and a live stable endpoint cannot exceed
$B$. Conservation gives the count. Strict energy descent gives existence.

More generally take any internally stable upper bound $e$ full on the
allowed sources, and start at $R=e\wedge B$. For each prefix ending at
$y$ with $a$ accepted and $d$ delivered, $R\le y\le e$ and
$a-d=|y|-|R|\le |e|-|R|$. Complete recovery always returns to $R$.
See `Window.prefix`, `Window.recover` and `Window.fromBase` in
[Interruptions.lean](../../lean/Sea/Interruptions.lean). The upper bound
$e=C$ permits all sources.

This generalizes the return of the gradient in [Moeller et al., Figure 1](https://anrg.usc.edu/www/papers/IPSN10_Moeller_Sridharan_Krishnamachari_Gnawali.pdf).
It gives no guarantee about how many offers were accepted, which IDs
leave, or how long it takes for service to resume.

## Connected nodes

- Uses [Every warm burst has the same service limit](cycles.md)
- Uses [What wakes a held queue after interference clears?](../hybrid/recovery.md)
- Enables [From distances to exact multi-source deliveries](geometry.md)
- Enables [Every prescribed order gets at least half the adaptive optimum](fixed-order.md)
- [Research index](../../INDEX.md)
