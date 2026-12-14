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

## Extensions to the graph results

The [graph guide](causeways/graphs.md) follows one calculation from
pressure to admitted counts. The following statements also apply when
some of its simplifying assumptions are removed. Names below are in
`Pressure` unless another namespace appears.

| ID | Declaration | What to vary or test |
|---|---|---|
| H10 | [Pressure](lean/Sea/Pressure.lean) · `Net`, `Step`, `Run` and [Saturation](lean/Sea/Saturation.lean) · `Fill` | Vertices can have any type with an explicit finite enumeration. Edge and exit relations admit parallel penalties and disconnected components. Test graph changes without changing node identities. |
| H11 | [Order bounds](lean/Sea/OrderBounds.lean) · `Stable.joined`, `Stable.met`, `Step.upper`, `Step.lower` | A stable bound can survive a move far from equilibrium. Use these lemmas for intermediate observation points or disjoint transfers. |
| H12 | [Energy](lean/Sea/Energy.lean) · `walk_energy`, `run_steps_bound` | Bound successful moves between arrivals without a particular queue discipline. Add waiting time per legal move to study deadlines. |
| H13 | [Profiles](lean/Sea/Profiles.lean) · `Peak`, `Base` and [Paths](lean/Sea/Paths.lean) · `peak_iff_walks`, `base_iff_walks` | Certify proposed profiles by local tight witnesses. Adapt the five [finite diagrams](lean/Causeway/GraphCases.lean) to multiple exit penalties or link budgets. |
| H14 | [Cycles](lean/Sea/Cycles.lean) · `History.warm` and [Program](lean/Sea/Program.lean) · `Program.two_probes`, `Program.repeat_once` | Vary burst lengths, saturation sources and recovery exit sets. Look for weaker conditions on changing internal edges under which two starting states still suffice. |
| H15 | [Monotonicity](lean/Sea/Monotone.lean) · `Expansion.contribution_mono`, `service_pos_iff_walk` | Upgrade individual capacities, links and thresholds. Price joint upgrades where a single blocked suffix has no marginal gain. |
| H16 | [Interruptions](lean/Sea/Interruptions.lean) · `Interruptions.Window.prefix`, `Window.concat`, `Window.complete` | Interleave accepted arrivals, pauses, partial service and tighter penalties without requiring stability at observation boundaries. Derive guarantees on admissions under measured service envelopes. |
| H17 | [Rank](lean/Sea/Rank.lean) · `rank_defect`, `rank_tight_iff` and [Subset](lean/Sea/Subset.lean) · `Input.subset_bound` | Distinguish shared physical storage from the overlap visible in a source group. Use Boolean selectors for traffic classes or regions. |
| H18 | [Tight](lean/Sea/Tight.lean) · `tight_selector` and [Deficit](lean/Sea/Deficit.lean) · `feasible_split` | These steps work on normalized submodular functions. Compare a residual flow implementation with the abstract selector and its tight witnesses. |
| H19 | [Greedy](lean/Sea/Greedy.lean) · `greedy_optimal` and [Priority](lean/Sea/Priority.lean) · `finite_priority_realized` | Pass from unlimited supply to finite demand and integer priorities. Test online allocation with hidden future priorities. |
| H20 | [Bipartite](lean/Sea/Bipartite.lean) · `Bipartite.robust_iff_hall` | Arbitrary incidence graphs realize the neighborhood problem. Use these as test cases for the best order chosen without feedback. |
| H21 | [Residual](lean/Sea/Residual.lean) · `Input.residual_refined`, `residual_room` | Separate unlimited future offers from one retry per loss. Bound the missed admissions using partial information about the final state. |
| H22 | [Markets](lean/Sea/Markets.lean) · `Relay.Markets.loss_floor`, `pooled_iff`, `one_bit_totals` | Use arbitrary joint outage laws and unequal capacities. Replace the live-lane report with the actual ACK process. |
| H23 | [Ledger](lean/Sea/Ledger.lean) · `WorkLedger.Balance.pool`, `Balance.periodic`, `Walk.cycle` and [Graded](lean/Sea/Graded.lean) · `return_cost` | Pool complete periods, detours and losses with packet IDs. Combine a distance potential with a conflict graph for airtime accounting. |
| H24 | [Line sweep](lean/Sea/LineSweep.lean) · `Line.Sweep.burst_prefix`, `recovery_prefix` and [line cost](lean/Sea/LineCost.lean) · `Line.Eager.period` | Stop the line before recovery finishes, cap retries, or charge requests for receiver state. Check whether either ratio reverses. |

## Reporting, path choice and installation

The [controller guide](causeways/controller.md) follows the queue example. These interfaces also apply to other observation processes, routing objectives and constraints.

| ID | Declaration | More general setting and use |
|---|---|---|
| H25 | [Telemetry](lean/Sea/Telemetry.lean) · `Clock`, `SourceCost` via [Distance](lean/Sea/Distance.lean), `graph_latest`, `freshest_iff` | Directed walks, arbitrary vertex types, startup, periodic phases and missing paths. Try different controller placements or choose phases subject to a reporting budget. |
| H26 | [Cone](lean/Sea/Cone.lean) · `Causal`, `Issued`, `cone_iff`, `first_time` | Arbitrary processor states, fields and command types. Price simultaneous bits sharing a control link and find a joint timing test. |
| H27 | [Decision](lean/Sea/Decision.lean) · `Law`, `optimal_iff`, `lottery`, `refinement_strict_iff` | Any trace and transcript types, any inhabited action type. Let actions be complete contingent plans or splits. Test where a finite message retains a common minimizing action. |
| H28 | [DecisionGarble](lean/Sea/DecisionGarble.lean) · `Garbling`, `bound`, `strict_iff` | Allows randomized translation conditional on a chosen target. Investigate loss-sensitive substitutes for deleted samples when the target includes future queue trajectories. |
| H29 | [DecisionPaths](lean/Sea/DecisionPaths.lean) · `Dual`, `Law.refined_path_regret` and [DecisionTime](lean/Sea/DecisionTime.lean) · `Law.timed_score` | Parallel arcs, arbitrary walk lengths, partial information and deterministic traversal times. Identify a cheap extra measurement that removes a positive crossing cost. Extend to random retry durations. |
| H30 | [Forecast](lean/Sea/Forecast.lean) · `History`, `Sealed`, `mixed_sealed` and [ForecastExtra](lean/Sea/ForecastExtra.lean) · `optimal_horizon`, `lottery_pooled` | Arbitrary prefixes, functions of multiple reports, negative temporal correlation and independent seeds. Investigate a shared interferer with delayed proxies and non-Markov dwell times. |
| H31 | [ControlCut](lean/Sea/ControlCut.lean) · `Stamps`, `Encoder`, `Implements`, `periodic_graph` and [RemoteControl](lean/Sea/RemoteControl.lean) · `repeat_possible` | A whole history can be encoded at each eligible node and time. Reduce encoder alphabets, expose local ACKs or vary computation latency without changing the data process. |
| H32 | [Schedule](lean/Sea/Schedule.lean) · `Use`, `worlds_tree` and [Remote](lean/Sea/Remote.lean) · `compare`, `wait_tradeoff` | Different age profiles on the same realization, allowing shared hidden intervals. Replace consecutive offers with sparse opportunities and vary the final decision deadline. |
| H33 | [Commitment](lean/Sea/Commitment.lean) · `Win`, [CommitmentSharp](lean/Sea/CommitmentSharp.lean) · `sharp_iff` and [CommitmentIdle](lean/Sea/CommitmentIdle.lean) · `idle_bound` | Arbitrarily dependent slot schedules for the mean test, and general drop and retry prices in the waiting model. Add a minimum delivery level or a second miss moment. |
| H34 | [StrictForecast](lean/Sea/StrictForecast.lean) · `bellman_lower`, [SwitchBudget](lean/Sea/SwitchBudget.lean) · `Budget` and [Calendar](lean/Sea/Calendar.lean) · `optimum` | Every increasing penalty on total misses, adaptive change counts and arbitrary fixed dates. Test policies with minimum residence time after each voluntary change. |
| H35 | [Delegation](lean/Sea/Delegation.lean) · `Program`, `simulation` and [Probe](lean/Sea/Probe.lean) · `minimum_iff`, `zero_iff` | Compare unbounded local memory, one-bit feedback and partial masks. Ask how many bits a controller must delegate when several paths can work simultaneously. |
| H36 | [Reconfigure](lean/Sea/Reconfigure.lean) · `held_exact`, [Review](lean/Sea/Review.lean) · `Stage`, `Plan`, `switch_cuts` and [ReviewLink](lean/Sea/ReviewLink.lean) · `physical_charge` | Variable review intervals, exogenous sign transitions and additive charge. Test irregular ages and a terminal value for the installed route. |
| H37 | [Disruption](lean/Sea/Disruption.lean) · `execute`, `blocked_step`, `fixed_iff` | A literal unavailable slot with fresh observation after setup. Replace the observation by silence or allow several slots of lost service and compare against a priced calendar. |
| H38 | [PolynomialDecision](lean/Sea/PolynomialDecision.lean) · `Tree`, `Tree.bounds`, `Tree.bracket`, `left_half`, `right_half` | Finite two-decision trees with polynomial signed costs. Extend to more reviews, check the transition-to-coefficient translation and apply a delivery floor. |
