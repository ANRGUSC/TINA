---
id: "proof-ledger"
title: "Account for every attempt on arbitrary directed walks"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-15"
depends_on: ["proof-work", "sea-pressure"]
enables: ["proof-line", "proof-matching-held", "proof-matching-queue"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Ledger.lean", "theorems": ["WorkLedger.Run.balance", "WorkLedger.Balance.pool", "WorkLedger.Balance.single", "WorkLedger.budget", "WorkLedger.Walk.cycle", "WorkLedger.drain_exists"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Graded.lean", "theorems": ["Pressure.recovery_cost", "Pressure.walk_debt", "Pressure.trace_debt"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Account for every attempt on arbitrary directed walks

Give each vertex a nonnegative integer label $d$ with $d(t)=0$ at the sink
and $d(u)\le1+d(v)$ on every legal hop. Hop distance is one possible
choice when the sink is reachable. Let $D$ sum those labels over a list of
packets at their current vertices. With offers $O$, losses $L$, queues
$Q_0,Q_1$, failed attempts $F$ and all attempts $T$,

$$T+D(L)+D(Q_1)=D(Q_0)+D(O)+F+\sum_{u\to v\ \text{successful}}(1+d(v)-d(u)).$$

An ACK followed by rejection places the lost packet at the receiving
vertex. A failed attempt followed by eviction can represent retry
exhaustion. Queue states carry vertex and packet labels. There is no
packet duplication or broadcast fan-out.

Each successful hop pays the decrease in distance plus a nonnegative
remainder. These decreases telescope. A closed walk contributes precisely
its length to the remainder. In a graded graph, each hop decreases the
label by one, so the remainder vanishes. If start and end occupancies are
equal at every vertex, their terms cancel even when packet identities
differ. Under a common source label $H$ and empty boundaries, the formula
reduces to $T=HY+F+\sum_{v\in L}(H-d(v))+\text{remainder}$. The loss
term can be negative on a detour. Omitting the remainder then gives a
misleading breakdown.

[Ledger.lean](../../lean/Sea/Ledger.lean) proves `WorkLedger.Run.balance`,
`Balance.pool`, `Balance.single`, `Walk.cycle` and `budget`. This identity
holds for restrictions of the listed events. Its clean-drain existence
result assumes unrestricted forwarding and a descending successor at
every nonsink vertex. There is no claim of refinement for TinyOS.
[Graded.lean](../../lean/Sea/Graded.lean) proves the queue-count version
`Pressure.recovery_cost` directly for legal pressure moves. In a cycle
returning to its initial state, $a$ admissions at $s$ cost exactly
$a\,d(s)$ successful hops including exits. Failures must be added.

## Connected nodes

- Uses [Why a lower attempt ratio can coexist with more failures](attempts.md)
- Uses [Legal transfers and equilibrium bounds](../sea/pressure.md)
- Enables [An unbounded gap on a single path](line.md)
- Enables [The full cost and delivery boundary for a held matching on any bipartite graph](matching-held.md)
- Enables [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- [Research index](../../INDEX.md)
