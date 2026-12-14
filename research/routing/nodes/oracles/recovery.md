---
id: "oracle-recovery"
title: "Independent recovery of all five anchors"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["anchor-five", "sea-capacity"]
enables: ["direct-bypass", "causeway-routing"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/Recovery.lean", "theorems": ["Routing.Recovery.advantage", "Routing.Recovery.buffer_boundary", "Routing.Recovery.equal_delay", "Routing.Recovery.no_bypass", "Routing.Recovery.flicker"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "anchors/scripts/anchors.py", "command": "python anchors/scripts/anchors.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent recovery of all five anchors

[Recovery.lean](../../lean/Causeway/Recovery.lean) converts equal-length
vectors of actions and working links into the queue model's slot outcomes.
`Routing.Recovery.advantage` and the four companion checks reduce in the Lean
kernel. They match [the packet simulator](../../anchors/scripts/anchors.py)
on rejections, deliveries, failures and attempts in both arms of all five
cases. The no-bypass case distinguishes idle slots from failures. The
flicker reverses the result when the alternative stays on the wrong route.

## Connected nodes

- Uses [Five paired traces](../../anchors/ANCHORS.md)
- Uses [How a missed slot becomes a loss](../sea/capacity.md)
- Enables [A route change has to beat the next admission](../direct/first-hit.md)
- Enables [When does backpressure win on both metrics?](../../causeways/routing.md)
- [Research index](../../INDEX.md)
