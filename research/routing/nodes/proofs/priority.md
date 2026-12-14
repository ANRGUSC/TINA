---
id: "proof-priority"
title: "One finite batch is optimal at every priority threshold"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-deficit"]
enables: ["oracle-priority"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Priority.lean", "theorems": ["Pressure.finite_priority_certificates", "Pressure.finite_priority", "Pressure.finite_priority_realized"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# One finite batch is optimal at every priority threshold

Give each source a nonnegative integer value per request. For a known,
finite multiset of requests there is one selection that attains all of
the following simultaneously among all admissible submultisets.

* Maximum total admissions, including zero-value requests.
* For every threshold $t$, maximum count with value greater than $t$.
* Maximum total admitted value.

Process requests in decreasing value and retain each if the retained
batch stays feasible. At every threshold, the high-value portion of
the selection is exactly a maximum-count selection for that restricted
input. The tight group witnessing its omitted demand supplies a separate
certificate. Summing the threshold counts gives total value. The final
batch admits an adaptive source order that tolerates every legal
settling schedule. This order can differ from the priority order used
for selection. Values concern admissions. No claim is made about the
identities of the packets that exit.

In [Priority.lean](../../lean/Sea/Priority.lean),
`finite_priority_certificates` proves simultaneous tight witnesses.
`finite_priority_realized` supplies a legal stable execution and
literal refusals for its omitted requests.

## Connected nodes

- Uses [The most overloaded source group certifies minimum loss](deficit.md)
- Enables [Direct checks of priorities and the retry correction](../oracles/priority.md)
- [Research index](../../INDEX.md)
