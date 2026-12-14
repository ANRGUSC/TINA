# Reusable results

The [short guide](causeways/routing.md) takes the shortest path to the
three comparisons. These declarations support broader experiments without
adding premises to those comparisons.

| ID | Declaration | More general setting and use |
|---|---|---|
| H1 | [Capacity.lean](lean/Sea/Capacity.lean) · `Routing.run_append`, `Routing.run_drops_last` | Arbitrary initial states and concatenated schedules. Carry residents across two outages without inserting a flush. |
| H2 | [Waiting.lean](lean/Sea/Waiting.lean) · `Waiting.drops_gap_le`, `delivered_gap_le` | Batches and partial service. Bound the harm of mistaking good slots for bad slots on matched traces. |
| H3 | [Relays.lean](lean/Sea/Relays.lean) · `Relay.lottery_joint_ratio`, `sharp_fair_ratio` | Finite private mixtures and an optimal fair-prior sequence. Use these as benchmarks for a delayed, asymmetric-prior sender. |
| H4 | [Information.lean](lean/Sea/Information.lean) · `Observation.simulation` | Any state, event, observation and action types. If one observation can be decoded from another, copy a policy pathwise. Test whether a global controller actually loses live information. |
| H5 | [Markov.lean](lean/Sea/Markov.lean) · `Routing.Markov.tree`, `total_add`, `total_conservation` | Integer-weighted sums of arbitrary path statistics. Add a cost for route changes and check its contribution separately. |
| H6 | [Order.lean](lean/Sea/Order.lean) · `Routing.Markov.excess_order` | Compare the future overflow from a given mismatch state and an existing miss count. Investigate conditioning on the start of an observed outage. |
| H7 | [Tandem.lean](lean/Sea/Tandem.lean) · `Tandem.runWith`, `flush_counts`, `drain_realizable` | Arbitrary retry schedules for pressure and legal orders of lossless recovery. Compare probe schedules or partial recovery against the complete flush. |
| H8 | [Recovery.lean](lean/Hybrid/Recovery.lean) · `Routing.Estimator.sampled_bounds` | Arbitrary initial estimate and number of good samples. Convert an observation bound to a delay bound under a specified probe schedule. |
| H9 | [Accounting.lean](lean/Hybrid/Accounting.lean) · `Diamond.window`, `budget` | Counts alone suffice for the two-hop work identity. Extend the event ledger to retry discard or an explicit price for probes before comparing total radio costs. |

[Research index](INDEX.md) · [Ranked open questions](FRONTIER.md)
