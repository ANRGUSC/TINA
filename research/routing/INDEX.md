# Finite queues and routing under delayed information

[Research queue](FRONTIER.md) · [Overview](README.md) · [Generalizations](HOOKS.md)

## Verified

- **Start here** · [How much traffic fits during an outage?](causeways/graphs.md)
- **Start here** · [When does backpressure win on both metrics?](causeways/routing.md)
- [Five paired traces](anchors/ANCHORS.md)
- [Five mixed-age routing examples](anchors/controller.md)
- [Five finite queue graphs](anchors/graphs.md)
- [One delayed observation can settle a routing decision](nodes/direct/controller.md)
- [A route change has to beat the next admission](nodes/direct/first-hit.md)
- [Compute the optimum without enumerating source subsets](nodes/direct/flow.md)
- [Plan a burst on your own graph](nodes/direct/plan.md)
- [A change in the ranking on three relay paths](nodes/direct/relay-hold.md)
- [Deriving a reaction lag from live link feedback](nodes/hybrid/estimator.md)
- [A paired diamond simulation with feedback on both sides](nodes/hybrid/network.md)
- [Which assumptions make the single-path gap disappear?](nodes/hybrid/path-checks.md)
- [What wakes a held queue after interference clears?](nodes/hybrid/recovery.md)
- [Common walks, discarded samples and correlated exits](nodes/oracles/age.md)
- [Independent replay of optimal delayed service](nodes/oracles/burst.md)
- [Independent checks of holds, charges and forecast reversals](nodes/oracles/calendar.md)
- [Independent build and reader review](nodes/oracles/cold-read.md)
- [Five million executions test the half guarantee and its limits](nodes/oracles/fixed.md)
- [Independent distance and capacity checks](nodes/oracles/geometry.md)
- [Independent build and reading of the graph results](nodes/oracles/graph-audit.md)
- [Independent enumeration of directed graphs and outage sets](nodes/oracles/graph-checks.md)
- [Independent enumeration of multi-source admissions](nodes/oracles/multi.md)
- [Direct checks of priorities and the retry correction](nodes/oracles/priority.md)
- [Independent recovery of all five anchors](nodes/oracles/recovery.md)
- [Independent search over schedules and information sets](nodes/oracles/search.md)
- [Three sharp limits on optimal service with a finite buffer](nodes/proofs/ack.md)
- [Exact admission against arbitrary legal transfer choices](nodes/proofs/admission.md)
- [A mixed-age guarantee on actual packet schedules](nodes/proofs/ages.md)
- [Why a lower attempt ratio can coexist with more failures](nodes/proofs/attempts.md)
- [One receiver slot can unlock arbitrarily many deliveries](nodes/proofs/bottleneck.md)
- [What mean errors imply about loss, attempts and waiting](nodes/proofs/commitment.md)
- [When a control graph forces a strict queue penalty](nodes/proofs/control.md)
- [Five controller examples on a directed graph](nodes/proofs/controller-cases.md)
- [Every warm burst has the same service limit](nodes/proofs/cycles.md)
- [The most overloaded source group certifies minimum loss](nodes/proofs/deficit.md)
- [When reconfiguration consumes a service slot](nodes/proofs/disruption.md)
- [Exactly how much burst traffic can a graph absorb?](nodes/proofs/distance.md)
- [Sharp delay thresholds with arbitrary later feedback](nodes/proofs/feedback.md)
- [Every prescribed order gets at least half the adaptive optimum](nodes/proofs/fixed-order.md)
- [A causal switch can chase yesterday’s good link](nodes/proofs/flips.md)
- [The flip threshold survives every finite buffer size](nodes/proofs/general-order.md)
- [From distances to exact multi-source deliveries](nodes/proofs/geometry.md)
- [Five explicit graph instances verified in Lean](nodes/proofs/graph-cases.md)
- [Every finite bipartite neighborhood constraint occurs at capacity two](nodes/proofs/hall.md)
- [The gradient returns after arbitrary interruptions](nodes/proofs/interruptions.md)
- [Account for every attempt on arbitrary directed walks](nodes/proofs/ledger.md)
- [An unbounded gap on a single path](nodes/proofs/line.md)
- [Exactly when delays and fixed updates force a loss](nodes/proofs/locked.md)
- [Two exact delay thresholds with arbitrary correlated outages](nodes/proofs/many-relays.md)
- [Waiting alone cannot lower losses in a single queue](nodes/proofs/one-queue.md)
- [A second threshold for transmission efficiency](nodes/proofs/pooled.md)
- [When every possible route pays for missing information](nodes/proofs/posterior.md)
- [One finite batch is optimal at every priority threshold](nodes/proofs/priority.md)
- [How many delayed exit bits prevent an overflow?](nodes/proofs/probe.md)
- [What can one installed program do with an ACK?](nodes/proofs/programs-feedback.md)
- [Two runs determine every stable starting state](nodes/proofs/programs.md)
- [Usable storage is a coverage function of the sources](nodes/proofs/rank.md)
- [Is it worth changing routes for a single hold?](nodes/proofs/reconfigure.md)
- [Measure the cost of refusing before queues settle](nodes/proofs/residual.md)
- [Which future reviews change the decision now?](nodes/proofs/review.md)
- [Exact storage before the first loss on a directed graph](nodes/proofs/saturation.md)
- [When can one report simulate another?](nodes/proofs/simulation.md)
- [How much storage can backpressure actually use?](nodes/proofs/storage.md)
- [Deferring transfers can cost an unbounded factor](nodes/proofs/timing.md)
- [Two directed walks certify the storage at a vertex](nodes/proofs/walks.md)
- [How a missed slot becomes a loss](nodes/sea/capacity.md)
- [What is a complete transcript worth?](nodes/sea/decisions.md)
- [Prediction at the age of actual use](nodes/sea/forecast.md)
- [Two limits on information advantages](nodes/sea/information.md)
- [Legal transfers and equilibrium bounds](nodes/sea/pressure.md)
- [What can a sender know about the next relay?](nodes/sea/relays.md)
- [Which measurements can influence this command?](nodes/sea/telemetry.md)

## Refuted

- [A fixed source order need not realize a feasible demand](nodes/friction/fixed.md)
- [Arbitrary partial bursts and changing graphs always settle uniquely](nodes/oracles/early.md)
- [A positive differential always makes more space useful](nodes/oracles/small-source.md)
- [Faster changes alone force a local win](nodes/oracles/volatility.md)
- [Replacing every report by a younger one always helps](nodes/oracles/younger.md)

## Partial

None in this cycle.

## Conjectural

- [Which mechanism explains the field advantage?](nodes/friction/attribution.md)

## Hook

None in this cycle.
