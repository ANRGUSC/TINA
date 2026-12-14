---
id: "proof-walks"
title: "Two directed walks certify the storage at a vertex"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-15"
depends_on: ["proof-saturation"]
enables: ["proof-distance", "proof-graph-cases", "proof-posterior"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Paths.lean", "theorems": ["Pressure.Peak.attains", "Pressure.Base.attains", "Pressure.peak_iff_walks", "Pressure.base_iff_walks"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Two directed walks certify the storage at a vertex

The equilibrium profiles can be computed using only topology and penalties.
The forward calculation concerns how much can arrive. The reverse calculation
concerns what must remain. Directed walks can revisit vertices.

* Start a label at $C_s$ at the source. For an edge $u\to v$ of penalty
  $h$, replace label $a$ by $\min(C_v,(a-h)^+)$. The largest label
  reaching $v$, or zero if none, equals $E_v$.
* Start at any exit with its penalty. Carry a label $a$ from $v$ back
  along $u\to v$ only if $a<C_v$. The new label at $u$ is $a+h$.
  The smallest of the reverse labels and $C_u$ equals $B_u$.

Why the strict inequality? A full receiver prevents an upstream transfer
even when the backlog differential is large. A downstream bound equal
to capacity tells its predecessor nothing.

Every stable vector with a full source bounds the forward labels from
above. Every live-stable vector bounds reverse labels from below. Both
bounds are attained whenever the fallback is insufficient. If a positive
peak value away from the source had no tight incoming constraint, lowering
it by one would contradict minimality. Trace tight predecessors backward.
The peak values strictly increase and are bounded. The dual argument
raises a base coordinate or follows a tight downstream edge to a strictly
smaller value. Positive internal penalties force both walks to terminate.

See `Pressure.peak_iff_walks` and `base_iff_walks` in
[Paths.lean](../../lean/Sea/Paths.lean). Both directions are checked.
These characterizations can certify a calculation without simulating
all the packet trajectories.

## Connected nodes

- Uses [Exact storage before the first loss on a directed graph](saturation.md)
- Enables [Exactly how much burst traffic can a graph absorb?](distance.md)
- Enables [Five explicit graph instances verified in Lean](graph-cases.md)
- Enables [When every possible route pays for missing information](posterior.md)
- [Research index](../../INDEX.md)
