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

## Longer runs and delayed control

The [short guide](causeways/epochs.md) follows one three-relay program. The following results allow different inputs.

| ID | Formal entry | What can change and how to use it |
|---|---|---|
| H39 | [Epoch](lean/Sea/Epoch.lean) · `run_expand`, `replay_counts`, `weighted_lower` | Any number of unit relays, incoming residents and finite action tapes. Test different review calendars while retaining exact attempt accounting through recovery. |
| H40 | [Renewal](lean/Sea/Renewal.lean) · `Process`, `Faithful.total_stat`, `Certificate.mixture` | Arbitrary joint state, innovations with any finite weights and private seeds. Compare two queue policies with an additional failed-link timer, or share a latent environmental state between paths. |
| H41 | [RenewalFlags](lean/Sea/RenewalFlags.lean) · `flags_bound`, `slice.first`, `slice.later`, `slice.compare_strict` | Keep redraw positions separate, then group by count. Test an initial command with weaker visibility, where individual placements can have negative margins but their average can still be positive. |
| H42 | [Odds](lean/Sea/Odds.lean) · `two_minima`, `finite_envelope`, `flag_denominators` | Signed coefficient differences, unequal odds denominators and two policy families. Test an override budget that changes the optimizing local rule with persistence. |
| H43 | [Three](lean/Sea/Three.lean) · `Sender.Checked` and [Recency](lean/Sea/Recency.lean) · `stable` | A sender can carry memory beyond the installed relay and current queues. Compare a confidence counter or a bounded test history by rechecking the three local inequalities. |
| H44 | [Lanes](lean/Sea/Lanes.lean) · `walk_spends` and [LanesRenewal](lean/Sea/LanesRenewal.lean) · `strict_test` | Arbitrary joint failure law and hold duration. Find the shortest hold certified by the miss masses when failures share an outage source. |
| H45 | [LanesLimit](lean/Sea/LanesLimit.lean) · `class_estimate`, `restricted_window`, `misses_invariant` | Restricted held-policy families and arbitrary slotwise classes containing the queue rule. Compute leading loss for a graph whose control paths deliver different mask projections. |
| H46 | [QueueBounds](lean/Sea/QueueBounds.lean) · `invariant`, `exceptional_cubics`, `witness_iff` | Signed integer continuation values and arbitrary prefix lengths. Test whether a different redraw law still admits two bounded differences and one exceptional decision. |
| H47 | [Frozen](lean/Sea/Frozen.lean) · `queue_lower` and [RatioFloor](lean/Sea/RatioFloor.lean) · `failure_bound`, `pooled_floor` | Arbitrary causal queue histories and fixed lists of independent segment lengths. Add a delivery constraint or weight a nongeometric dwell law over these lists. |
| H48 | [TailDrops](lean/Sea/TailDrops.lean) · `path_upper`, `held_bound` and [BellmanDrift](lean/Sea/BellmanDrift.lean) · `Kernel.propagate` | Distinguish rejections from lost setup offers. Any finite equal-mass rows can carry signed costs. Change the relative energy of a failed exit, then test whether an eventual drift certificate still separates the policies. |

## Rare redraws and age-dependent control

The [short entry](causeways/rare.md) starts with the packet checks
in [Rare.lean](lean/Causeway/Rare.lean) and the concrete arithmetic
in [RareBracket.lean](lean/Hybrid/RareBracket.lean). These more
general components support other questions.

| ID | Declaration | What it permits and where to use it |
|---|---|---|
| H49 | [RareResidual](lean/Sea/RareResidual.lean) · `from_rows`, `telescope`, `rare` | Any finite common-mass Bellman rows, signed costs, terminal payments and time-dependent error estimates. Replace constant-age comparisons with a bounded periodic schedule and estimate a finite correction to the crossing. |
| H50 | [RareClock](lean/Sea/RareClock.lean) · `grid`, `matched` | The grid bound needs an averaging inequality and axis estimates only. Use a controller with four relays, action-dependent delay or compressed reports and test which of the fixed-point and frozen-horizon hypotheses survive. |
| H51 | [RareLaw](lean/Sea/RareLaw.lean) · `storage`, `absolute_total`, `continuation`, `repair`, `atom_total` | Storage works on arbitrary tapes and the expectation bound accepts any finite integer law. The three-lane continuation comparisons and the atom calculation can be tested under nonexchangeable exit laws. Seek an optimal tie rule maximizing the paired win probability. |
| H52 | [RareReports](lean/Sea/RareReports.lean) · `Transport`, `certificate`, `report_invariant` | A finite report space, any nonnegative transport with invariant left weights and arbitrary control-dependent state transitions over those reports. Generate report tables for other fixed ages and certify an explicit finite error even at histories becoming impossible. Paid reports may require a common upper bound for several transports. |
| H53 | [RareLocal](lean/Sea/RareLocal.lean) · `triangular`, `closed_form` | Arbitrary integer copy and redraw weights and all horizons from two. Extract a correction to the limiting queue loss before minimizing across tied held actions. Check whether other exchangeable redraw laws retain the same reduction. |
| H54 | [RareStandby](lean/Hybrid/RareStandby.lean) · `common`, `arbitrary` | Overlapping candidate dates, arbitrary installation and finite boundary terms. Change report order or use irregular date weights. Determine when a nonconstant periodic route beats every fixed standby route. |

## Delivery floors, target rates and the value of a spare relay

The [worked packet example](causeways/rate.md) uses
[Rate](lean/Causeway/Rate.lean) and [RateDual](lean/Sea/RateDual.lean).
The [finite graph comparison](nodes/proofs/joint-graph.md) uses
[Spare](lean/Causeway/Spare.lean). The following components support
questions beyond those two examples.

| ID | Declaration | What it generalizes and where to apply it |
|---|---|---|
| H55 | [RateGeneral](lean/Sea/RateGeneral.lean) · `dist_covers`, `finite_geometric`, `repair` | Arbitrary finite signed vectors, kernels and terminal slack. Convert regional approximation into a cost at a strict floor. Test a shrinking slack next. |
| H56 | [RateDual](lean/Sea/RateDual.lean) · `mix_tight`, `equality`, `two_point` | Any finite weighted law with zero-delivery programs allowed. Add paid probes or different per-attempt energy costs before finding the supporting price. |
| H57 | [RateProbe](lean/Sea/RateProbe.lean) · `martingale`, `fresh_slot`, `residuals` | Symbolic continuation values, partial test sets and simultaneous service. Recompute the rows for a fourth relay or nonuniform interference within one draw. |
| H58 | [HeldRate](lean/Sea/HeldRate.lean) · `shrink`, `accumulated`, `support` | Arbitrary exposure counts, copy weights and run lengths. Measure the price paid for a delivery target within one packet of the maximum. |
| H59 | [FixedRate](lean/Sea/FixedRate.lean) · `quadratic`, `accumulate`, `queue_ratio` and [SharpRate](lean/Sea/SharpRate.lean) · `merge`, `cubic` | Interval checks with arbitrary certificate coefficients and an unresolved lane. Test for another supported schedule at fixed copying probability. |
| H60 | [PairPrice](lean/Hybrid/PairPrice.lean) · `same_history`, `span` and [Idle](lean/Hybrid/Idle.lean) · `idle_mean`, `lines` | General history maps and marked returns separate a route change from an idle in place. Determine the finite-scale cost of waiting with the same installed relay. |
| H61 | [SlowLimit](lean/Sea/SlowLimit.lean) · `dated`, `partialResponse`, `overlap` | Arbitrary fast masks and sequences of overlapping commands on dead queues. Test whether a late bit can change energy after it stops affecting drops. |
| H62 | [MatchTests](lean/Sea/MatchTests.lean) · `omission_cost`, `vector`, `premium` | Common availability and arbitrary graph counts. Sharpen the premium above the least-cost vector region on graphs with one spare relay. |
| H63 | [MatchFlow](lean/Sea/MatchFlow.lean) · `packet`, `telescope`, `prices`, `lane_prices` | Arbitrary holds of at least two slots and heterogeneous relay marginals. Add differentiated source guarantees or first-hop costs. |
| H64 | [AgedGraph](lean/Sea/AgedGraph.lean) · `silent`, `optimum`, `premium` | Mixed-age gaps, weighted histories and a matching extension hypothesis. Close the remaining cost interval for positive scaled age or replace the common clock with separate clocks. |

## From one spare relay to a delay threshold

The [worked example](causeways/spare.md) takes the path through
[HiddenTen](lean/Causeway/HiddenTen.lean). [SparePrice](lean/Causeway/SparePrice.lean)
provides an independent short-epoch certificate. [SpareJoint](lean/Causeway/SpareJoint.lean)
handles simultaneous strict comparisons. The following results can also
be used without specializing to two sources, three relays or fair bits.

| ID | Declaration | Generalization and next use |
|---|---|---|
| H65 | [SpareDrift](lean/Sea/SpareDrift.lean) · `probes`, `Certificate.drift`, `Certificate.finite` | Bound adaptive batches and arbitrary partial openings with a potential. Search for a certificate when two spare labels can be tested in sequence. |
| H66 | [SpareCount](lean/Sea/SpareCount.lean) · `ledger`, `epochs`, `line`, `longFloor` | Retain recovery, redraw and finite boundary charges with arbitrary success weights. Compute when a strict cost gap survives on a finite run. |
| H67 | [SpareSilent](lean/Hybrid/SpareSilent.lean) · `Rule.coupled`, `Rule.dichotomy`, `finite` | Couple indistinguishable tests with arbitrary history updates. Permit changing evidence from another circuit and measure the value of exposing its final bit. |
| H68 | [SpareAllocation](lean/Sea/SpareAllocation.lean) · `repair`, `topUp`, `dominates`, `allocation` | Weighted repairs and allocation with tied gains for many conditional rows. Test source-specific rewards or noisy monitors whose probabilities depend on earlier decisions. |
| H69 | [SpareAge](lean/Sea/SpareAge.lean) · `Table.probe`, `Table.step`, `Table.tight` | A bounded waiting table to price the option of returning to a relay. Add an explicit resource cost for every position reserved on a dead report. |
| H70 | [SparePlateau](lean/Sea/SparePlateau.lean) · `strongProbe`, `combine`, `premium`, `rank` | Separate live and dead transition weights, cap a signed price and retain protected matching rank. Test relay-specific marginals or report ages at the boundary of attainable load. |

## From shared retries to arbitrary matching graphs

The [two-group example](causeways/multi.md) instantiates [MultiTwin](lean/Causeway/MultiTwin.lean). These reusable arguments are independent of the particular potential table.

| ID | Declaration | Generalization and next use |
|---|---|---|
| H71 | [MultiDrift](lean/Sea/MultiDrift.lean) · `Plan.simultaneous`, `Certificate.probes`, `Certificate.finite` | Arbitrary state, test and action types, compulsory batches and adaptive histories. Price a probe whose status is hidden by simultaneous observations on another route. |
| H72 | [MultiBlock](lean/Sea/MultiBlock.lean) · `decode`, `Trial.lastHistory`, `Trial.excess`, `budget` | Label predicates, branching trials and separate virtual and physical occupancies. Couple a skipped observation to a later queue report under overlapping interference. |
| H73 | [MultiCross](lean/Sea/MultiCross.lean) · `deficit`, `retained`, `search`, `interval` | General rank increments, retention, and cleared price inequalities. Sharpen the bound of one mean interval or track constraints that bind near capacity. |
| H74 | [MultiAlarm](lean/Sea/MultiAlarm.lean) · `thinning`, `survival`, `threshold`, `bounded` | Biased bit words, latent alarms and residual packets over arbitrary interval lengths. Replace a dedicated set of monitors by tests a sender makes anyway. |
| H75 | [MultiMixed](lean/Sea/MultiMixed.lean) · `criterion`, `witness`, `order`, `optimal`, `reveal`, `diminishing` | Hereditary feasibility with minimal obstructions and nested ranks. Test unequal live probabilities and characterize which report orders retain simultaneous optimality. |

## Silent changes and transmission prices

The [three-relay calculation](causeways/return.md) uses [ReturnExample](lean/Causeway/ReturnExample.lean) alone. The following comparisons apply to much larger schedules.

| ID | Declaration | Generalization and next use |
|---|---|---|
| H76 | [ReturnProbe](lean/Sea/ReturnProbe.lean) · `force`, `Step.stationary`, `Rounds.loss` | Commuting marks with unequal odds and arbitrary compulsory subtrees. Bound a test made partway through a staggered redraw. |
| H77 | [ReturnMass](lean/Sea/ReturnMass.lean) · `Tree.potential`, `Tree.live`, `Tree.attenuation` | Finite adaptive stopping at any leaf, with a lower bound on depth. Seek a uniform exponential estimate as the slope approaches break-even. |
| H78 | [ReturnCompare](lean/Sea/ReturnCompare.lean) · `Omit.bounds`, `Flagged.stationary`, `lower`, `forget` | Compare failed and working marks by deleting tests and pricing replacements. Extend to a signal that identifies only one of several refreshed regions. |
| H79 | [ReturnFlag](lean/Sea/ReturnFlag.lean) · `silent`, `advance`, `extend`, `constant`, `floor`, `trigger`, `separation` | Charge conditional loss to a compulsory batch or a forced sequence of indistinguishable actions. Seek a sharper last supporting slope and exact prices under correlated draws. |
| H80 | [ReturnRank](lean/Sea/ReturnRank.lean) · `Batch.later`, `Pair.payment`, `Extension.signs`, `Extension.forget` | Align observations across different slot positions and assign branch-dependent test costs. Extend the matroid construction to six simultaneous sends at fair exits or exhibit a necessary recheck. |

## Mixed ages, finite schedules and prices

The [four-world example](causeways/age.md) needs only one general import. The [finite price comparison](nodes/proofs/age-joint.md) uses the standard library. These modules preserve the broader results.

| ID | Lean declarations | Generality and next use |
|---|---|---|
| H81 | [AgeDecision](lean/Sea/AgeDecision.lean) · `Experiment`, `total`, `gap`, `common`, `obstruction`, `Fails`, `Varies`, `cell`, `hit`, `sandwich` | Replace the two choices by arbitrary payoffs and any supported masks. Optimize weighted full recovery with sensors covering multiple labels, or price the loss from an unobserved region. |
| H82 | [AgeRank](lean/Sea/AgeRank.lean) · `Menu`, `Law`, `subset_rank`, `extend_optimum`, `common_iff_modular`, `zeroLoss_iff_extremes`, `zeroLoss_iff_noPair`, `strictLoss_iff_witness` | Finite hit scores need only a nonempty menu and full support. Check two extremes of a cell, extract a winning action or exhibit four conflicting live sets. Seek a weighted-service analogue. |
| H83 | [AgeCycles](lean/Sea/AgeCycles.lean) · `erase`, `maximum`, `upper`, `lower`, `finiteHorizon` | Bounds on arbitrary finite directed walks with integer weights. Put a price on changing a command by tracking its predecessor, then test whether the resulting rewards satisfy a uniform replay bound. |
| H84 | [AgeStore](lean/Sea/AgeStore.lean) · `coupling`, `empty_replay`, `cycle_replay`, `closed_unique`, `weighted_replay`, `transfer_lower` | Heterogeneous capacities, arbitrary event words, arbitrary starts and finite weighted mask copies. Seek extension to exogenous source inventories. Test monotonicity again before allowing drops or multiple commodities. |
| H85 | [AgePrice](lean/Sea/AgePrice.lean) · `Tests.charge`, `Tests.price`, `matroidPrice`, `independentObstruction`, `rankOnePrice`, `rankOneObstruction`, `Three.maskTable`, `Three.balance_iff`, `Three.endpoint` | Test trees with conditional success floors and separate rank charges. Optimize conditional floors by test order, or compute the price of a coarser signal between change flags and a full mask. |

## Local acknowledgements and screening by a finite buffer

The [short path](causeways/tree.md) uses a single isolated exit. The other modules separate the quality of evidence, the stopping rule and the comparison of two finite policies.

| Hook | Lean declarations | What varies and a concrete test |
|---|---|---|
| H86 | [TreeSilence](lean/Sea/TreeSilence.lean) · `Counter`, `clear`, `clean_lower`, `bound`, `shutdown`, `opportunities`, `no_more` | Vary integer gain, window, capacity, attempt timing and the initial number of successes. Add a separate refresh update and bound how often it must run to sustain a specified delivery floor. |
| H87 | [TreeDetect](lean/Sea/TreeDetect.lean) · `firstHit_eq`, `matched_next`, `reflected_work`, `queue_matches_failures`, `Plan`, `credit_identity`, `tree_bound`, `finite_lower`, `matched_run`, `ratio_unbounded` | Transfer alarms through any preserved state relation. Try unequal likelihood jumps for a drop from 0.9 to 0.5. Price probes when an idle turn hides an outcome. |
| H88 | [TreeLag](lean/Sea/TreeLag.lean) · `conditional`, `table`, `table_delivery`, `strict_q`, `strict_delivery`, `mass`, `gap_mono`, `mismatch_bounds`, `feedback_optimal` | Vary both prior means after orienting by the selected acknowledgement. Replace a known sign by a reciprocal beacon of unknown reliability and look for observable bounds on decision errors. |
| H89 | [TreeCross](lean/Sea/TreeCross.lean) · `blend`, `casteljau`, `value_strict`, `rational_strict`, `rational_tie_unique`, `positive_below`, `negative_above` | Given ordered Bernstein coefficients, certify one sign across a rational interval. Subdivide the interval when feedback or energy costs create multiple crossings. Check coefficient generation from decision trees inside Lean. |

[TreeAnchors](lean/Causeway/TreeAnchors.lean) connects the older margin trace to the retained update. Its `slow` and `fast` theorems compare the two pairs of pooled counts by cross multiplication. [TreeExample](lean/Causeway/TreeExample.lean) keeps a short route to the shutdown proof.
