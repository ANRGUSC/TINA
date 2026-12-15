---
id: "oracle-multi-audit"
title: "Independent replay of the shared and mixed observations"
state: "S8"
track: "oracle"
status: "verified"
branch_budget_remaining: null
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["causeway-multi", "proof-multi-mixed", "proof-multi-twin", "proof-multi-cross", "oracle-multi-return", "proof-multi-complete"]
enables: []
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/MultiTwin.lean", "theorems": ["Routing.MultiTwin.capacity", "Routing.MultiTwin.advance", "Routing.MultiTwin.length", "Routing.MultiTwin.initial", "Routing.MultiTwin.bounded", "Routing.MultiTwin.probe", "Routing.MultiTwin.mixed", "Routing.MultiTwin.allRows", "Routing.MultiTwin.tight", "Routing.MultiTwin.counts", "Routing.MultiTwin.copy_bound", "Routing.MultiTwin.exceptional", "Routing.MultiTwin.finite", "Routing.MultiTwin.strict"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/MultiMixed.lean", "theorems": ["Routing.MultiMixed.combine", "Routing.MultiMixed.criterion", "Routing.MultiMixed.witness", "Routing.MultiMixed.fair", "Routing.MultiMixed.order", "Routing.MultiMixed.optimal", "Routing.MultiMixed.reveal", "Routing.MultiMixed.diminishing"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/multi_mixed.py", "command": "python scripts/experiments/multi_mixed.py", "last_exit_code": 0}, {"path": "scripts/experiments/multi_twin.py", "command": "python scripts/experiments/multi_twin.py", "last_exit_code": 0}, {"path": "scripts/experiments/multi_plot.py", "command": "python scripts/experiments/multi_plot.py", "last_exit_code": 0}, {"path": "scripts/experiments/multi_history.py", "command": "python scripts/experiments/multi_history.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent replay of the shared and mixed observations

The [worked example](../../causeways/multi.md) and [mixed report proof](../proofs/multi-mixed.md) were read from a separate directory with just the reader text, Lean, scripts and figures. The reader had no exploration notes. The isolated clean build and warning-as-error axiom audit passed for the first 1,716 declarations. Adding [MultiMixed](../../lean/Sea/MultiMixed.lean) and rerunning the build and audit brought the count to 1,724. No placeholders were found. Only `Classical.choice`, `propext` and `Quot.sound` appeared. The reader replayed the original 88 commands, then the figure and mixed-age program, including the two custom examples. The [finite history replay](../../scripts/experiments/multi_history.py) below was also run separately and added to the suite. The full repository [verification receipt](../../.rising-sea/verification.json) records the combined run.

## What the independent calculations checked

* The reader matched all 100 integer-scaled entries in the [Lean potential](../../lean/Causeway/MultiTwin.lean) against the [rational policy solution](../../scripts/experiments/multi_twin.py). A separate direct enumeration of the 64 labelled masks for each of 1,089 profiles checked 69,696 cases. Each of the 36 settled pairs had one tight count profile. This does not imply uniqueness of a policy on labelled queues. The comparisons at $(32,33)$ and its reversal are intentional failures of the weaker two-test candidate.
* The [chart](../../multi.svg) was rendered and the [plot check](../../scripts/experiments/multi_plot.py) reproduced the five rational crossing brackets and the quarter-interval example. The green curve prices queue service at held capacity. The separate queue example operates at full queue capacity instead.
* The [mixed-age checks](../../scripts/experiments/multi_mixed.py) returned $H=21/16$ on two sources and three relays with survival factors $1,1/2,0$. They returned $H=2381/1024$ on the four-source example. Source masks `7 4` with survival factors `1/2 1 0` give $H=Y=5/4$. This last case shows why a shared neighbor alone does not identify a losing pair of slow reports.
* An independent [finite history enumeration](../../scripts/experiments/multi_history.py) sums 405,504 stationary three-relay mask paths. It conditions on two successive report vectors, then independently scores every feasible assignment under each conditional law. All 5,760 conditional choices by the greedy rule maximize expected live opportunities. All 90 combinations of topology, age vector and probability law match the prefix formula. The 150 circuit witness bounds hold. This checks the finite opportunity calculation before the queue occupancy correction.

Review clarified the roles of the three mandatory retries, how the two-test comparison discards one observation, how to compute the fresh expectation, and which marks are visible to the policy. It also separated the finite history bound from the queue interpretation and the limit. In the mixed-age example, the fixed order is optimal for throughput. Price minimization can call for different choices.

## Scope of the evidence

The formal history model verifies finite inequalities given its input trees. The reduction from a physical queue policy, the laws of the hidden redraws, rank arguments, compactness and the limiting policies are written proofs. Exact rational enumerations test implementations and small cases. They do not establish universal attainment of the [smaller graph program](../proofs/multi-graph.md) under hidden redraws. The [converging finite experiments](../proofs/multi-limit.md) supply a separate characterization.

## Connected nodes

- Uses [Can a retry on one route save attempts on a different route?](../../causeways/multi.md)
- Uses [Which delays actually cost throughput?](../proofs/multi-mixed.md)
- Uses [The value of a third automatic retry on a shared clock](../proofs/multi-twin.md)
- Uses [A joint advantage before one mean redraw interval on any matching graph](../proofs/multi-cross.md)
- Uses [Does a silent redraw reveal too much to the optimizer?](multi-return.md)
- Uses [An exact price calculator for any complete matching graph](../proofs/multi-complete.md)
- [Research index](../../INDEX.md)
