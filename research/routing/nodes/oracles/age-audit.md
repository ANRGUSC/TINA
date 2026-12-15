---
id: "oracle-age-audit"
title: "What was checked in the age and feedback cycle"
state: "S8"
track: "oracle"
status: "verified"
branch_budget_remaining: null
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["causeway-age", "proof-age-joint", "proof-age-mask", "proof-age-refresh", "proof-age-transfer", "oracle-age-robust", "oracle-age-literature", "friction-age-history", "friction-age-mask", "friction-age-product"]
enables: ["sea-tree-model"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_census.py", "command": "python scripts/experiments/age_census.py", "last_exit_code": 0}, {"path": "scripts/experiments/age_series.py", "command": "python scripts/experiments/age_series.py", "last_exit_code": 0}, {"path": "scripts/experiments/age_mask.py", "command": "python scripts/experiments/age_mask.py", "last_exit_code": 0}, {"path": "scripts/experiments/age_joint.py", "command": "python scripts/experiments/age_joint.py", "last_exit_code": 0}]}
extension_hooks: []
---

# What was checked in the age and feedback cycle

## Reproduction

Run `uv run python scripts/verify.py --clean` from the routing directory. The [verification receipt](../../.rising-sea/verification.json) records the Lean toolchain, theorem count, permitted axioms, hashes of normalized experiment outputs, and graph counts. The [short proof](../../causeways/age.md) is a separate way to start with a single example. The [anchor set](../../anchors/age.md) also covers the two-route and three-relay prices.

A fresh reader used an isolated copy containing the short proof, anchors, Lean sources and executables without the development notes. The reader repeated the build, all axiom checks, the conflict, series, mask and joint scripts, and the finite price arithmetic. This exposed an ambiguous distinction between copying and both links working, missing service assumptions in the short examples and a live benchmark that the series script did not print. These have been corrected. The single-bit reversal has its own exhaustive replay in the [finite comparison](../proofs/age-joint.md).

## Scope of verification

| Layer | Checked | Boundary |
|---|---|---|
| [Common choices](../../lean/Sea/AgeDecision.lean) and [hit rank](../sea/age-rank.md) | Lean proves equivalences on the support, a hitting condition, the general weighted pair test, the two extreme completions test and existence of optimal finite policies. | The link between physical report delays and the support or information gap is a written probability argument. |
| [Finite walks](../sea/age-cycles.md) and [storage](../sea/age-store.md) | Lean checks cycle bounds for integer rewards and ordered buffer replay, including cumulative departures over arbitrary event words. | The product graph, the correlated posterior filter, the block sandwich, delayed test schedule and convergence are written proofs. |
| [Prices](../sea/age-price.md) | Lean derives the conditional testing charge and matroid inequality, the two rank obstructions and the three-relay arithmetic including the sharp witness. | The stochastic reductions, observability, invariant-law comparison, queue policy and limits are written proofs. |
| [Finite comparison](../proofs/age-joint.md) | Lean checks cleared numerical inequalities and the final comparison. Python checks the rational bounds, including the binomial sums. | The hypotheses on rates and failed attempts are proved in the text. The large example is an analytic certificate. Neither a full Lean network implementation nor a simulation of 1,280 relays is claimed. |
| [Series](../proofs/age-series.md), [many paths](../proofs/age-many.md) and [scaling](../proofs/age-scale.md) | Exact small recursions, period means, finite-state occupancy laws and [226,944 frozen starts](../proofs/age-log.md) check the constructions. | The simultaneous limits, intermediate plateau and logarithmic price theorem are written proofs. |
| [Refresh](../proofs/age-refresh.md) and [policy transfer](../proofs/age-transfer.md) | Exact maximization over small classes and evaluation of frozen certified policies. | Adaptive optimality concerns one draw of common-reliability independent bits on a matroid. The transfer grid is evidence only. |
| [Literature](age-literature.md) | Source and theorem comparisons cover the requested five areas. | This is a partial survey. A direct static predecessor is credited. Absence from the review does not establish priority. |

## How to falsify the model assumptions

The [finite oracle](age-robust.md) separates live opportunities, entries, successful exits and prices. Its two-epoch ordering can change when scoring deliveries. A receipt is information about service, available only at a later decision. The [age clipping argument](../proofs/age-receipt.md) uses a common redraw clock and a fixed finite plant. With separate clocks a strict counterexample survives even a grant of earlier path-success histories. For an experiment varying just the information charge, the mandatory observation stream adds exactly the charge divided by actual rate. This translation does not model airtime loss. The finite example charges every monitored bit. Its queue advantage disappears with the extra service bit even if the controllers keep their original commitment times.

The [rank-independent price claim](../friction/age-mask.md) concerns a sender seeing the **mask before service**. It fails even with independent routes. The [older notification theorem](../proofs/return-flag.md) still concerns an announcement after opening the epoch. When applying the new bounds to a different system check especially entrance reliability, forced retries, the order of admissions and exits, the availability of terminal recovery and whether observations include immediate successes.

## Connected nodes

- Uses [When do two stale reports cost a delivery?](../../causeways/age.md)
- Uses [One queue policy beats both held optima below a mean redraw interval](../proofs/age-joint.md)
- Uses [What a live mask saves over queues](../proofs/age-mask.md)
- Uses [Which reports should be refreshed?](../proofs/age-refresh.md)
- Uses [How much does a wrong live probability cost?](../proofs/age-transfer.md)
- Uses [Which comparisons survive paid signalling, receipts and short runs?](age-robust.md)
- Uses [Which parts of the age and feedback results follow from prior work?](age-literature.md)
- Uses [The complete-history optimum is convex in the deterministic survival factors](../friction/age-history.md)
- Uses [A live mask saves at most a constant divided by the delivery floor](../friction/age-mask.md)
- Uses [Independent fresh links always give a product of path posteriors](../friction/age-product.md)
- Enables [The local radio and the two forwarding rules](../sea/tree-model.md)
- [Research index](../../INDEX.md)
