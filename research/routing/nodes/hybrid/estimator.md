---
id: "hybrid-estimator"
title: "Deriving a reaction lag from live link feedback"
state: "S6"
track: "hybrid"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-16"
depends_on: ["direct-bypass"]
enables: ["hybrid-recovery", "hybrid-network", "sea-tree-model"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Hybrid/Estimator.lean", "theorems": ["Routing.Estimator.consistent", "Routing.Estimator.pressure_trace", "Routing.Estimator.tree_trace", "Routing.Estimator.live_feedback", "Routing.Estimator.remove_margin"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Deriving a reaction lag from live link feedback

[Estimator.lean](../../lean/Hybrid/Estimator.lean) removes the assumed
reaction time from the persistent bypass example. Both rules observe
every local attempt. The two candidate receivers are sinks with equal
rates. Link A is down and B works. Units are tenths of ETX. Start with
$a=10,b=12$. Update the selected link after each attempt by
$e\gets\lfloor(9e+z)/10\rfloor$, where $z=50$ on failure and 10 on
success. A failed slot costs one data attempt. The sample 50 is a
modeling choice. Each slot has one new arrival and at most one attempt.
Use the same explicit drain as the single-buffer comparison.

Pressure requires $10q>2\min(a,b)$ and then takes the cheaper link.
The tree starts on A and switches when B is cheaper by at least 15
tenths. Once selected, B only improves. This restricted state machine
is sufficient for this persistent outage. **Both rules learn locally.**

* The pressure trace holds twice, fails once, then sends on B. After
  the failure $a=14$ and $b\le12$, with at least three queued at the
  next decision for any $K\ge3$.
* The tree sees successive values $10,14,17,20,23,25,27$. The sixth
  failure makes the improvement reach 15. Future attempts all succeed.

`Routing.Estimator.live_feedback` proves for $L\ge7, K\ge3$ that
pressure has one failure and $(4-K)^+$ losses. The tree has six failures
and $(7-K)^+$ losses. The ratio gain is strict, both gains hold for
$3\le K\le6$. At $K=3$, changing just the parent margin to zero makes the
tree switch after a single failure. `Routing.Estimator.remove_margin`
then gives a strict tree win on both metrics at every $L\ge7$.

This is a sensitivity result for the specified integer estimator. The
[BCP paper](https://anrg.usc.edu/www/papers/IPSN10_Moeller_Sridharan_Krishnamachari_Gnawali.pdf)
§4.3 uses ACK-based smoothing and a retry group. The
[CTP paper](https://geometry.stanford.edu/lgl_2024/papers/gfjml-ctp-09/gfjml-ctp-09.pdf)
§4.1 describes the parent margin. Neither protocol's exact estimator
or timer sequence has been inferred from those parameters.

## Connected nodes

- Uses [A route change has to beat the next admission](../direct/first-hit.md)
- Enables [What wakes a held queue after interference clears?](recovery.md)
- Enables [A paired diamond simulation with feedback on both sides](network.md)
- Enables [The local radio and the two forwarding rules](../sea/tree-model.md)
- [Research index](../../INDEX.md)
