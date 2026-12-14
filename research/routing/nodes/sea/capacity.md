---
id: "sea-capacity"
title: "How a missed slot becomes a loss"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-15"
depends_on: ["anchor-five"]
enables: ["oracle-recovery", "direct-bypass", "proof-flips", "sea-information", "proof-commitment"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Capacity.lean", "theorems": ["Routing.run_append", "Routing.run_drops_last", "Routing.drops_last", "Routing.conservation", "Routing.accounting", "Routing.delivery_pos"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["Compose multiple blocks without resetting the resident queue."]
---

# How a missed slot becomes a loss

[Capacity.lean](../../lean/Sea/Capacity.lean) treats a schedule as a map on
queue states. Concatenation of lists acts by composition (`Routing.run_append`),
so a prefix can be examined without draining between blocks. A state stores the
resident count, rejections, deliveries and attempts. The schedule specifies
outcomes and may come from a feedback policy. There is one offer before each
service opportunity. A hit sends one, a failure retains the packet and an idle
slot consumes no attempt. The initial queue is empty and the capacity is
$K=k+1$. Only the terminal measurement drains the queue reliably.

For a nonempty word $w=u x$ with final slot $x$, write $M(u)$ for the number
of misses (failures and idle slots) in $u$, and $F(w)$ for failed attempts.
With a superscript plus denoting the positive part, the exact identities are

$$D=(M(u)-k)^+, \qquad Y=|w|-D, \qquad T=Y+F(w).$$

For the first identity, induct on the prefix, starting with occupancy $q$
and previous loss $D_0$. The answer becomes $D_0+(q+M(u)-k)^+$.
A hit cancels the new arrival unless the queue was full, in which case one
drop has already occurred. A miss uses one spare place or charges that drop.
The last service cannot affect the last admission. The other two identities
telescope over per-slot counter changes and the drain. Any nonempty word
delivers at least one packet, so comparisons by cross multiplication are safe.

These identities require unit offers and the specified drain. They do not
require independent link states, a stochastic model, or a particular routing rule.

## Connected nodes

- Uses [Five paired traces](../../anchors/ANCHORS.md)
- Enables [Independent recovery of all five anchors](../oracles/recovery.md)
- Enables [A route change has to beat the next admission](../direct/first-hit.md)
- Enables [A causal switch can chase yesterday’s good link](../proofs/flips.md)
- Enables [Two limits on information advantages](information.md)
- Enables [What mean errors imply about loss, attempts and waiting](../proofs/commitment.md)
- [Research index](../../INDEX.md)
