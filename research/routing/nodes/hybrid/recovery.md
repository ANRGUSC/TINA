---
id: "hybrid-recovery"
title: "What wakes a held queue after interference clears?"
state: "S7"
track: "hybrid"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-16"
depends_on: ["hybrid-estimator", "sea-information", "proof-storage"]
enables: ["causeway-routing", "hybrid-network", "proof-work", "open-attribution", "anchor-graphs", "proof-cycles", "proof-interruptions", "sea-tree-model", "proof-tree-silence"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Hybrid/Recovery.lean", "theorems": ["Routing.Estimator.hold_forever", "Routing.Estimator.sampled_bounds", "Routing.Estimator.eventual_eligibility", "Routing.Estimator.residue"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/estimator.py", "command": "python scripts/experiments/estimator.py", "last_exit_code": 0}]}
extension_hooks: []
---

# What wakes a held queue after interference clears?

[Recovery.lean](../../lean/Hybrid/Recovery.lean) considers a single good
link after the outage, no arrivals, zero destination backlog, penalty
parameter two and ETX in integer tenths $e\ge10$. The positive-weight
gate is closed when $10q\le2e$.

1. In a data-only estimator the held state supplies no sample. At fixed
   occupancy, recomputing the same weights leaves the state unchanged for
   every horizon (`Routing.Estimator.hold_forever`).
2. Each perfect external observation updates $e$ to
   $\lfloor(9e+10)/10\rfloor$. While above ten it falls at least one
   tick per observation. At fixed $q$, eligibility is attained in at most
   $e-10$ successful samples iff $q\ge3$ (`eventual_eligibility`).
3. With a perfect estimate, $t$ recovery opportunities leave exactly
   $\max(\min(q,2),q-t)$ packets (`residue`). Two residents can remain
   indefinitely. The reliable flush used to compare admitted traffic in
   the burst theorems therefore needs its own justification.

The independent [estimator tests](../../scripts/experiments/estimator.py)
cover 812 capacity and length pairs, 931 initially closed states and
525,348 policy and truth-history pairs for the independent-link theorem.
They track packet identities and replay the gated recovery. Successful
side observations are optional model inputs. Neither the fixed integer
estimator nor its two-packet residual describes the published floating
queue implementation by itself.

## Connected nodes

- Uses [Deriving a reaction lag from live link feedback](estimator.md)
- Uses [Two limits on information advantages](../sea/information.md)
- Uses [How much storage can backpressure actually use?](../proofs/storage.md)
- Enables [When does backpressure win on both metrics?](../../causeways/routing.md)
- Enables [A paired diamond simulation with feedback on both sides](network.md)
- Enables [Why a lower attempt ratio can coexist with more failures](../proofs/attempts.md)
- Enables [Which mechanism explains the field advantage?](../friction/attribution.md)
- Enables [Five finite queue graphs](../../anchors/graphs.md)
- Enables [Every warm burst has the same service limit](../proofs/cycles.md)
- Enables [The gradient returns after arbitrary interruptions](../proofs/interruptions.md)
- Enables [The local radio and the two forwarding rules](../sea/tree-model.md)
- Enables [When the queue sender stops learning, and how to keep it transmitting](../proofs/tree-silence.md)
- [Research index](../../INDEX.md)
