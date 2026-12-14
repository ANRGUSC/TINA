# Finite queues and routing under delayed information

[Research queue](FRONTIER.md) · [Overview](README.md) · [Generalizations](HOOKS.md)

## Verified

- **Start here** · [When does backpressure win on both metrics?](causeways/routing.md)
- [Five paired traces](anchors/ANCHORS.md)
- [Five finite queue graphs](anchors/graphs.md)
- [A route change has to beat the next admission](nodes/direct/first-hit.md)
- [Deriving a reaction lag from live link feedback](nodes/hybrid/estimator.md)
- [A paired diamond simulation with feedback on both sides](nodes/hybrid/network.md)
- [Which assumptions make the single-path gap disappear?](nodes/hybrid/path-checks.md)
- [What wakes a held queue after interference clears?](nodes/hybrid/recovery.md)
- [Independent build and reader review](nodes/oracles/cold-read.md)
- [Independent distance and capacity checks](nodes/oracles/geometry.md)
- [Independent enumeration of directed graphs and outage sets](nodes/oracles/graph-checks.md)
- [Independent recovery of all five anchors](nodes/oracles/recovery.md)
- [Independent search over schedules and information sets](nodes/oracles/search.md)
- [Why a lower attempt ratio can coexist with more failures](nodes/proofs/attempts.md)
- [One receiver slot can unlock arbitrarily many deliveries](nodes/proofs/bottleneck.md)
- [Every warm burst has the same service limit](nodes/proofs/cycles.md)
- [Exactly how much burst traffic can a graph absorb?](nodes/proofs/distance.md)
- [Sharp delay thresholds with arbitrary later feedback](nodes/proofs/feedback.md)
- [A causal switch can chase yesterday’s good link](nodes/proofs/flips.md)
- [The flip threshold survives every finite buffer size](nodes/proofs/general-order.md)
- [Account for every attempt on arbitrary directed walks](nodes/proofs/ledger.md)
- [An unbounded gap on a single path](nodes/proofs/line.md)
- [Two exact delay thresholds with arbitrary correlated outages](nodes/proofs/many-relays.md)
- [Waiting alone cannot lower losses in a single queue](nodes/proofs/one-queue.md)
- [A second threshold for transmission efficiency](nodes/proofs/pooled.md)
- [Two runs determine every stable starting state](nodes/proofs/programs.md)
- [Exact storage before the first loss on a directed graph](nodes/proofs/saturation.md)
- [How much storage can backpressure actually use?](nodes/proofs/storage.md)
- [Two directed walks certify the storage at a vertex](nodes/proofs/walks.md)
- [How a missed slot becomes a loss](nodes/sea/capacity.md)
- [Two limits on information advantages](nodes/sea/information.md)
- [Legal transfers and equilibrium bounds](nodes/sea/pressure.md)
- [What can a sender know about the next relay?](nodes/sea/relays.md)

## Refuted

- [Arbitrary partial bursts and changing graphs always settle uniquely](nodes/oracles/early.md)
- [A positive differential always makes more space useful](nodes/oracles/small-source.md)
- [Faster changes alone force a local win](nodes/oracles/volatility.md)

## Partial

None in this cycle.

## Conjectural

- [Which mechanism explains the field advantage?](nodes/friction/attribution.md)

## Hook

None in this cycle.
