---
id: "proof-delegation"
title: "What can one installed program do with an ACK?"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-age-schedule", "proof-ack"]
enables: ["proof-disruption", "causeway-controller"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Delegation.lean", "theorems": ["Delegation.recover", "Delegation.simulation", "Delegation.local_trace", "Delegation.metrics"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# What can one installed program do with an ACK?

If the controller may delegate the final port choice, the bounds for locked ports can disappear. At installation, store one bit containing the initially live port. Attempt the stored port. On success leave it unchanged. On failure invert it. **This single unchanged program produces exactly the local ACK trace for every sign sequence.** No further controller messages are necessary. No Markov assumption is used here.

More generally, every always-active policy based on the complete history up through the previous slot can be compiled into a fixed program with growing memory. The program knows its own choice. If it succeeds that port was working. Otherwise the opposite port was working. Append that identity to the reconstructed history and run the next decision. Induction gives equality of the service traces and of any statistic of them. An actuator allowed such a program can match the local rule regardless of control distance.

[Delegation.lean](../../lean/Sea/Delegation.lean) defines `Program`. Its methods receive only time, memory, the program's chosen port and the ACK. `simulation` proves the history construction and `local_trace` and `metrics` prove the one-bit result. The decoder is [Remote.decode_correct](../../lean/Sea/Remote.lean).

The proof requires exactly one live port, unambiguous ACKs, no idle steps, and freedom to use the locally selected port. It prices changes to the installed program at zero after installation. If **each next-hop change itself** has a hard delay or blackout, the decoder alone cannot remove that cost. With several working ports or another cause of failure the decoder can be ambiguous.

## Connected nodes

- Uses [A mixed-age guarantee on actual packet schedules](ages.md)
- Uses [Three sharp limits on optimal service with a finite buffer](ack.md)
- Enables [When reconfiguration consumes a service slot](disruption.md)
- Enables [What can an optimal controller recover from old reports?](../../causeways/controller.md)
- [Research index](../../INDEX.md)
