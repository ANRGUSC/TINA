---
id: "oracle-rate-audit"
title: "Replaying the delivery-floor and graph results"
state: "S8"
track: "oracle"
status: "verified"
branch_budget_remaining: null
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["causeway-rate", "sea-rate-dual", "sea-price-probe", "proof-sharp-fixed", "hybrid-pair-price", "proof-rate-frontier", "proof-matching-queue", "proof-matching-held", "proof-aged-graph", "proof-joint-graph", "oracle-rate"]
enables: []
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/Rate.lean", "theorems": ["Routing.Rate.represent", "Routing.Rate.all_queues", "Routing.Rate.deterministic", "Routing.Rate.support3", "Routing.Rate.all_mixtures", "Routing.Rate.queue_infeasible", "Routing.Rate.queue_values", "Routing.Rate.queue_attained", "Routing.Rate.one_command", "Routing.Rate.held_three", "Routing.Rate.on_dead", "Routing.Rate.held_values", "Routing.Rate.held_optimum", "Routing.Rate.frozen_probe", "Routing.Rate.redraw_probe", "Routing.Rate.two_epoch_points", "Routing.Rate.before_bound", "Routing.Rate.before_value", "Routing.Rate.queue_six", "Routing.Rate.frozen_lower", "Routing.Rate.frozen_attained", "Routing.Rate.left_endpoints", "Routing.Rate.redraw_coins"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/Spare.lean", "theorems": ["Routing.Spare.retention", "Routing.Spare.blocks", "Routing.Spare.feasible", "Routing.Spare.both"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/MatchTests.lean", "theorems": ["Routing.MatchTests.sum_eq", "Routing.MatchTests.tested", "Routing.MatchTests.identity", "Routing.MatchTests.omission_cost", "Routing.MatchTests.telescope", "Routing.MatchTests.copies", "Routing.MatchTests.additions", "Routing.MatchTests.stretch", "Routing.MatchTests.competition", "Routing.MatchTests.vector", "Routing.MatchTests.premium", "Routing.MatchTests.strict", "Routing.MatchTests.aggregate", "Routing.MatchTests.complete"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/MatchFlow.lean", "theorems": ["Routing.MatchFlow.boundary", "Routing.MatchFlow.packet", "Routing.MatchFlow.marginal", "Routing.MatchFlow.history", "Routing.MatchFlow.telescope", "Routing.MatchFlow.aggregate", "Routing.MatchFlow.lower", "Routing.MatchFlow.upper", "Routing.MatchFlow.packet_totals", "Routing.MatchFlow.flags", "Routing.MatchFlow.prices", "Routing.MatchFlow.lane_prices", "Routing.MatchFlow.matched", "Routing.MatchFlow.matched_total", "Routing.MatchFlow.drain", "Routing.MatchFlow.rescale"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/AgedGraph.lean", "theorems": ["Routing.AgedGraph.splitMass", "Routing.AgedGraph.silent", "Routing.AgedGraph.changedReturn", "Routing.AgedGraph.partition", "Routing.AgedGraph.matchingValue", "Routing.AgedGraph.complement", "Routing.AgedGraph.ceiling", "Routing.AgedGraph.history", "Routing.AgedGraph.simultaneous", "Routing.AgedGraph.optimum", "Routing.AgedGraph.rejection", "Routing.AgedGraph.premium"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/rate_frontier.py", "command": "python scripts/experiments/rate_frontier.py", "last_exit_code": 0}, {"path": "scripts/experiments/rate_oracle.py", "command": "python scripts/experiments/rate_oracle.py", "last_exit_code": 0}, {"path": "scripts/experiments/matching_queue.py", "command": "python scripts/experiments/matching_queue.py", "last_exit_code": 0}, {"path": "scripts/experiments/matching_held.py", "command": "python scripts/experiments/matching_held.py", "last_exit_code": 0}, {"path": "scripts/experiments/aged_graph.py", "command": "python scripts/experiments/aged_graph.py", "last_exit_code": 0}, {"path": "scripts/experiments/queue_rate.py", "command": "python scripts/experiments/queue_rate.py", "last_exit_code": 0}, {"path": "scripts/experiments/price_cross.py", "command": "python scripts/experiments/price_cross.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Replaying the delivery-floor and graph results

A fresh reader worked from a separate copy of the
[short entry](../../causeways/rate.md), Lean sources, scripts and
figures. The copy excluded the research notes, failed approaches,
development logs and build products. A clean build with Lean 4.19.0
and a replay of all 68 registered Python commands succeeded.
The auditor rebuilt the final [four graph checks](../../lean/Causeway/Spare.lean)
and reran the axiom audit after those declarations were added.
The final audit covers 1,536 public declarations. The placeholder
scan found none. The only reported axioms were `propext`,
`Quot.sound` and `Classical.choice`.

The reader independently enumerated 243 one-epoch trees, producing
19 distinct expected pairs. The maximum of $67y-24t$ was 7, reached
at exactly the two advertised pairs. The best feasible pure price
was $107/40$. On six offers the two command-line examples reproduced
the means and mixture weights. Startup matters. The held calculation
uses ABC at date $-3$, AB at $-2$ and A at $-1$. The short entry now
spells out that history and the absence of service feedback. It
also distinguishes the unconstrained throughput calculation at
positive delay from service at minimum price.

## What is checked where?

* [Rate](../../lean/Causeway/Rate.lean) derives one-epoch and frozen
  six-offer queue optimality from packet transitions. The common
  [supporting line argument](../sea/rate-dual.md) treats private
  mixtures. In changing environments the two finite solvers and
  [independent mask trees](rate.md) check the reported optima.
  An arbitrary invocation of the solver is a computation, without
  a generated Lean proof for that invocation.
* [Probe identities](../sea/price-probe.md), [paired histories](../hybrid/pair-price.md)
  and [finite interval bounds](../proofs/sharp-fixed.md) check
  different parts of the efficiency analysis. The charge over
  invisible redraws, ODE argument, policy limits, stochastic
  conditioning and uniqueness of the crossing are written proofs.
  The queue calculator imports the interval formulas from the price
  comparison. The independent finite proofs use separate recursions.
* [Queue observations](../proofs/matching-queue.md) use conditional
  omission accounting. [Held matchings](../proofs/matching-held.md)
  use per-relay balance. The [aged report](../proofs/aged-graph.md)
  calculation uses a finite posterior experiment checked against
  uncompressed histories. Lean proves algebraic and counting
  implications. The graph constructions, conditional probability
  estimates and limits are in the notes.
* [Joint separation](../proofs/joint-graph.md) has an explicit finite
  instance. Lean checks the retention interval, block arithmetic,
  feasibility and two simultaneous strict inequalities **from**
  the stated count bounds. The paper supplies those hypotheses
  for the scheduled and held policies.

The [full receipt](../../.rising-sea/verification.json) records
the graph and hashes of the replay evidence. Every tracked Lean
theorem has an explicit axiom query in
[the audit](../../lean/Audit/All.lean). The upstream repository's
25 tests were also run separately.

## Connected nodes

- Uses [The price of a delivery guarantee](../../causeways/rate.md)
- Uses [One supporting line certifies a delivery floor](../sea/rate-dual.md)
- Uses [What the next queue test does to a price bound](../sea/price-probe.md)
- Uses [One unresolved lane gives the sharp queue price above half rate](../proofs/sharp-fixed.md)
- Uses [Charging a skipped test at the next return](../hybrid/pair-price.md)
- Uses [An exact finite optimizer for a required delivery rate](../proofs/rate-frontier.md)
- Uses [Exactly which source rates cost three attempts on a graph?](../proofs/matching-queue.md)
- Uses [The full cost and delivery boundary for a held matching on any bipartite graph](../proofs/matching-held.md)
- Uses [A graph scaling law for stale reports](../proofs/aged-graph.md)
- Uses [One spare relay gives simultaneous improvements at large report ages](../proofs/joint-graph.md)
- Uses [Raising the delivery floor can reverse the cost ranking](rate.md)
- [Research index](../../INDEX.md)
