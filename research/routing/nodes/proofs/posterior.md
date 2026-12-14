---
id: "proof-posterior"
title: "When every possible route pays for missing information"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-decisions", "proof-walks", "oracle-age"]
enables: ["proof-controller-cases", "causeway-controller"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/DecisionPaths.lean", "theorems": ["Routing.Decision.Law.path_value", "Routing.Decision.Law.shortest_iff", "Routing.Decision.Dual.certificate", "Routing.Decision.Law.path_regret", "Routing.Decision.Law.common_walk_iff", "Routing.Decision.Law.cut_bound", "Routing.Decision.Law.strict_iff_cut", "Routing.Decision.Law.common_refined_walk_iff", "Routing.Decision.Law.refined_path_regret"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/DecisionTime.lean", "theorems": ["Routing.Decision.Law.timed_score", "Routing.Decision.Law.timed_shortest_iff", "Routing.Decision.Detour.reversal", "Routing.Decision.Detour.values"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# When every possible route pays for missing information

Commit to a finite directed walk from $s$ to $t$ in a fixed graph with at least one such walk. Use a finite law with nonnegative integer weights and nonnegative integer costs, clearing denominators for rational data. Parallel arcs, cycles and shared segments are allowed. In world $w$ each traversal of arc $e$ costs $c_w(e)$. For each history, solve the shortest-path problem with arc prices $\sum_{w:H(w)=h}m_wc_w(e)$. This follows by exchanging the sums over worlds and traversals. Correlated arcs pose no difficulty. Condition on the entire transcript, including other reporters.

There is a second shortest-path calculation that measures **regret against full information** directly. Let $d_w(v)$ be the shortest distance from $v$ to $t$, capped at the shortest distance from $s$ to $t$. Use the cap at vertices that cannot reach $t$. For $e=(u,v)$ define

$$
r_w(e)=c_w(e)+d_w(v)-d_w(u)\ge0,\qquad
R_h(e)=\sum_{w:H(w)=h}m_w r_w(e).
$$

The labels telescope along every completed walk. Its total slack in one world equals its cost minus that world’s optimum. Hence

$$
V(H)-V(\text{full})=\sum_h \operatorname{dist}_{R_h}(s,t).
$$

A class ties exactly when the arcs tight in **all** its positive worlds contain a walk from $s$ to $t$. Equivalently, regret is positive precisely when some class has a directed cut separating $s$ from $t$ with strictly positive $R_h$ on every forward crossing. A minimum crossing price $k$ certifies at least $k$ weighted regret. For the converse, if the slack distance is positive, take vertices with positive remaining slack distance as the source side. The same calculation compares partial information by using finer classes as worlds and their already weighted posterior prices as tolls.

For example, give three equally likely worlds a common free prefix and three exits. Exit $i$ costs one only in world $i$. Each pair of worlds shares a free route. The cut across the three exits charges one on every crossing, so a single committed route loses $1/3$ in expectation. A bit revealing whether exit one is costly suffices to avoid the loss if the exit choice is still open.

[DecisionPaths.lean](../../lean/Sea/DecisionPaths.lean) proves `Law.path_value`, `Law.shortest_iff`, `Dual.certificate`, `Law.path_regret`, `Law.common_walk_iff`, `Law.cut_bound`, `Law.strict_iff_cut`, `Law.common_refined_walk_iff` and `Law.refined_path_regret`.

## A shared exit can favor a detour

Both routes use the same uncertain final arc. Every hop lasts one slot and costs one. A blocked exit adds 16 cost units. It was blocked one slot before departure and independently flips each slot with probability $3/4$. A traversal after $u$ slots uses a forecast horizon $1+u$.

| Route | Exit use | Predicted blockage at use | Cost priced at departure | Cost priced at use |
|---|---:|---:|---:|---:|
| $0\to2\to3$ | $+1$ | $5/8$ | 6 | 12 |
| $0\to1\to2\to3$ | $+2$ | $7/16$ | 7 | 10 |

At departure both routes would see blockage probability $1/4$ if they used the exit immediately. The detour wins when each traversal uses its own forecast. One fresh departure bit lowers the optimum to $33/4$. Take the direct route if currently blocked and detour otherwise. Full hindsight attains $159/32$.

[DecisionTime.lean](../../lean/Sea/DecisionTime.lean) proves `Law.timed_score` and `Law.timed_shortest_iff` for deterministic traversal durations. `Detour.reversal` and `Detour.values` check all eight sign traces and exhaust the feasible walks. Random retry durations and end-to-end survival probabilities need separate models.

## Connected nodes

- Uses [What is a complete transcript worth?](../sea/decisions.md)
- Uses [Two directed walks certify the storage at a vertex](walks.md)
- Uses [Common walks, discarded samples and correlated exits](../oracles/age.md)
- Enables [Five controller examples on a directed graph](controller-cases.md)
- Enables [What can an optimal controller recover from old reports?](../../causeways/controller.md)
- [Research index](../../INDEX.md)
