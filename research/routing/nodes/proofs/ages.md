---
id: "proof-age-schedule"
title: "A mixed-age guarantee on actual packet schedules"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-locked", "proof-commitment", "oracle-burst", "proof-controller-cases"]
enables: ["proof-delegation", "causeway-controller"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Schedule.lean", "theorems": ["Remote.worlds_tree", "Remote.worlds_length", "Remote.active_misses"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Remote.lean", "theorems": ["Remote.any_misses", "Remote.expected_misses", "Remote.no_free_wait", "Remote.drop_floor", "Remote.compare", "Remote.decode_correct"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/RemoteCut.lean", "theorems": ["ControllerExamples.Cut.from_graph", "ControllerExamples.Cut.delays_and_errors", "ControllerExamples.Cut.mixed_win", "ControllerExamples.Cut.held_marker"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# A mixed-age guarantee on actual packet schedules

The one-slot forecast can be used repeatedly on **one physical trajectory**. A schedule lists pairs of a service time $t$ and a report age $d$ with $0\le d\le t\le H$. A policy may use any function of the exposed history through $t-d$. The [schedule](../../lean/Sea/Schedule.lean) evaluates the policy on that prefix, reconstructs the true sign at $t$, and records a success, a failure or an idle. `Remote.worlds_tree` proves that counting the repeated traces gives exactly the total obtained by the weighted recursion.

Write $e(d)=(1-\rho^d)/2$ for nonnegative persistence $\rho$. `Remote.any_misses` and `expected_misses` in [Remote.lean](../../lean/Sea/Remote.lean) show that the minimum expected number of misses is $\sum e(d)$. Reusing the last sign attains the bound. Overlap between unseen intervals can strongly correlate the mistakes. This is why the sum alone need not settle a question about drops. `drop_floor` and `no_free_wait` allow strategic waiting. `compare` uses the sharp [mean test](commitment.md) and requires active service.

### Eight offers

Use the control graph of the [five examples](../../anchors/controller.md), but now A and B both identify the same working port. B reports at times $0,4,\ldots$ over one hop, A at $1,5,\ldots$ over three. Add a return hop. Slot 1 starts with a known initial sign. Measurements arriving exactly at the deadline count. From slots 1 to 8 the newest known timestamps are $0,0,0,0,1,4,4,4$. The ages at use are $1,2,3,4,4,2,3,4$.

For $q=1/4$, $K=2$, the minimum prefix errors are $45/16$ for the remote and $7/4$ for the local ACK rule. Over all eight services the minima are $105/32$ and $2$. The mean test gives $6(7/4)+7 < 7(45/16)$. Thus **every active remote controller** loses on both metrics, even one that receives every missing sample up to its newest timestamp. For the actual values see the [exact optimization](../oracles/burst.md). This calculation gives more than the sign of the drop difference. The remote has at least $29/16$ expected drops, the local at most $3/2$, hence a gap of at least $5/16$ packets.

[RemoteCut.lean](../../lean/Causeway/RemoteCut.lean) derives the ages using `ControllerExamples.Cut.from_graph`. Its `delays_and_errors` and `mixed_win` prove the integer masses and physical comparison. The separate `held_marker` example adds a two-slot hold to the two-sensor case and uses the exact [joint criterion](locked.md).

## Connected nodes

- Uses [Exactly when delays and fixed updates force a loss](locked.md)
- Uses [What mean errors imply about loss, attempts and waiting](commitment.md)
- Uses [Independent replay of optimal delayed service](../oracles/burst.md)
- Uses [Five controller examples on a directed graph](controller-cases.md)
- Enables [What can one installed program do with an ACK?](programs-feedback.md)
- Enables [What can an optimal controller recover from old reports?](../../causeways/controller.md)
- [Research index](../../INDEX.md)
