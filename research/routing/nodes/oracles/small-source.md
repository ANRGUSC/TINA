---
id: "refuted-buffer"
title: "A positive differential always makes more space useful"
state: "S3"
track: "oracle"
status: "refuted"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-storage"]
enables: ["causeway-routing"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/Storage.lean", "theorems": ["Tandem.small_source"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/tandem.py", "command": "python scripts/experiments/tandem.py", "last_exit_code": 0}]}
extension_hooks: []
---

# A positive differential always makes more space useful

A source with one place and relay with three, zero penalty, four offers,
and no missed retry opportunities reverses both metrics. The differential
retains two and loses two, at eight attempts for two deliveries. The tree
retains three and loses one, at eleven attempts for three deliveries.
Once the relay holds one packet the source can never strictly exceed it.
This is `Tandem.small_source` in
[Storage.lean](../../lean/Causeway/Storage.lean).

The independent [tandem enumeration](../../scripts/experiments/tandem.py)
checks 114,750 retry masks and parameter choices plus 25,344 longer and
larger cases with all retries. For $S=K=11,H=2,n=21$, pressure has one
source loss and zero relay losses. Increasing $S$ to 13 removes that
loss. This verifies the numerical boundary and preserves the counterexample.

## Connected nodes

- Uses [How much storage can backpressure actually use?](../proofs/storage.md)
- Enables [When does backpressure win on both metrics?](../../causeways/routing.md)
- [Research index](../../INDEX.md)
