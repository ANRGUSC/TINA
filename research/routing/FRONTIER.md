# Next research questions

[Overview](README.md) · [Index](INDEX.md) · [Reusable results](HOOKS.md) · [Checkpoint](.rising-sea/state.json)

**How much useful transmission time is enough to keep the advantage?**
On a line, the delivery gap is unbounded with a full recovery period,
yet it vanishes in the short-window controls. On arbitrary graphs the
[retry correction](nodes/proofs/residual.md) measures how much reachable
space a fast burst left unused. The next step is to predict this term
before observing the endpoint.

## Ranked next experiments

Score adds unification, blocker removal and falsifiability, then subtracts
redundancy. Each ranges from 1 to 5. The admission threshold is 11.
Budget counts allowed revisions to the abstraction. All seven items below
are open. No checked result has a pending proof obligation.

| Rank | Test and starting point | Score | Next route | Budget |
|---:|---|---|---|---:|
| 1 | Derive a service or deadline bound for early refusals. Compare two outages on a shared channel, carrying residents, deadlines and link estimates. Charge probes and retries. [H11–H12, H16, H21, H23–H24](HOOKS.md) | 5+5+5−1 = 14 | S1 | 3 |
| 2 | Can the best source order chosen in advance always guarantee a fraction $1/2+\epsilon$ of the adaptive optimum for some fixed $\epsilon>0$? [Fixed order](nodes/proofs/fixed-order.md) | 5+5+4−1 = 13 | SD + S1 | 2 each |
| 3 | Prove that the [flow planner](nodes/direct/flow.md) selects a safe source without enumerating tight groups. Connect a verified residual-network certificate to the admission theorem. | 5+4+5−1 = 13 | S1 | 2 |
| 4 | Replace a certified live relay with actual ACK observations. Do equal marginal outage probabilities still give equal optimal losses? [Multiple relays](nodes/proofs/many-relays.md) | 5+4+4−1 = 12 | SD | 2 |
| 5 | Bound priority loss when future demand is unknown, and distinguish admitted value from delivered value under FIFO and LIFO. [Finite priorities](nodes/proofs/priority.md) | 5+4+4−1 = 12 | SD | 2 |
| 6 | Do disjoint simultaneous transfers preserve the serial bounds under stale reports with a margin for estimation error? [Interruptions](nodes/proofs/interruptions.md) | 4+4+5−2 = 11 | S1 | 3 |
| 7 | What is the optimal delayed pooled cost for each asymmetric two-relay prior? [Earlier lower bound](nodes/proofs/pooled.md) | 4+4+5−2 = 11 | SD | 2 |

### What could overturn a candidate result?

1. Change only the live-frame budget on the [line](nodes/hybrid/path-checks.md)
   and [diamond](nodes/hybrid/network.md). Compare cumulative departures
   with current-batch IDs. Try to reverse delivery and attempt rankings
   independently. Compare local-only readiness on the delayed fork with
   downstream progress. A full source can have no legal outgoing move
   while its receiver still has work.
2. On [incidence graphs](nodes/proofs/hall.md) minimize over relaxation
   outcomes for each word, then maximize over words. A family approaching
   half even after that maximization defeats any uniform improvement.
   The [triangle](nodes/friction/fixed.md) only rules out a guarantee of one.
3. Search for an unmarked source whose residual neighborhood reaches a
   tight group excluding it. Replay any witness using [the subset planner](nodes/direct/plan.md).
   The Python search already scales beyond subset enumeration. The open
   task is to prove its algorithmic refinement in Lean.
4. Pair correlated laws with identical marginals on three or four relays.
   Enumerate causal policies after each ACK. Compare losses and pooled
   cost after the first try to identify the value of the next bit.
5. Give two sources access to just one shared slot. Hide a later
   high-value request until a low-value one is admitted. Test priorities
   with and without packet replacement.
6. On the fork and cycle, seek a guarded move that violates the pressure
   condition on current queues or a permanent stall after reports refresh.
7. Enumerate the first-cycle candidate policies below. A better interior
   mixture than both endpoints would refute the cost conjecture.

## What the second cycle resolved

The [graph guide](causeways/graphs.md) covers exact saturation, gated
recovery, topology, optimal admission, fixed-order and early refusal
bounds. The [two-run law](nodes/proofs/programs.md) handles arbitrary
saturated programs with fixed internal constraints. The [ledger](nodes/proofs/ledger.md)
accounts for detours and the [line](nodes/proofs/line.md) separates
both metrics. The [planner](nodes/direct/flow.md) implements the
subset calculation with a grouped flow. The Lean results stop at the
mathematical admission and selection statements.

Complete recovery with a fixed pressure gate is settled at the level
of queue counts. Active estimator evolution and bounded airtime remain
open. The [new relay thresholds](nodes/proofs/many-relays.md) settle when
strict improvement is inevitable in that model. The exact best delayed
cost for every asymmetric instance is a more detailed question.

## Earlier candidate tests and scores

The following first-cycle entries are retained as the original research
record. Rows 1–4 now feed the service, observation and stale-report
questions above. Row 5 remains a separate refinement at its original
score.

| Rank | Question | Score | Route | Budget |
|---:|---|---|---|---:|
| 1 | Do both gains persist under the actual recovery rule? | 5+5+5−1 = 14 | S1 | 3 |
| 2 | For how many assignments are the two outages indistinguishable? | 5+5+4−1 = 13 | SD | 2 |
| 3 | What changes when service, probes and retries compete for airtime? | 5+5+4−1 = 13 | S1 | 3 |
| 4 | Which modeled decisions match the packet-level implementations? | 5+5+3−1 = 12 | SD | 2 |
| 5 | What is the optimal pooled cost with asymmetric priors and delayed feedback? | 4+4+5−2 = 11 | S1 | 2 |

### Original tests for those five questions

1. **Recovery.** Compose two outages using [H1 and H7–H8](HOOKS.md).
   Preserve data, virtual backlog and estimator state between episodes.
   Compare ACK-only updates, paid probes and explicit gate release. Seek
   the shortest reversal or a drain bound under a stated activation rule.
   Start just above and below the [two-packet threshold](nodes/hybrid/recovery.md).
2. **Effective delay.** Couple the two [outage worlds](nodes/proofs/feedback.md)
   with identical private randomness. Record the first decision where an
   ACK, congestion bit, overheard packet, beacon or local estimator
   distinguishes them. Count earlier assignments and compare with $K$
   and $2K$. Switch margin and a half-full flag require separate tests.
3. **Airtime.** Introduce one shared transmission opportunity, a per-packet
   retry limit and charged probes one at a time. Use [H2](HOOKS.md) on a
   common service trace. Once schedules diverge, seek a new bound or
   minimal reversal. Record retry discard separately from buffer overflow.
4. **Protocol fidelity.** Replay matched channel opportunities and
   arrivals against versioned implementations. Log the first departure
   from a modeled transition. Toggle that mechanism alone. Compare
   ACK timing, receiver admission, LIFO eviction, real and virtual queues,
   null traffic, retries, estimator updates, loop repair and beacons.
   See the [field hypothesis](nodes/friction/attribution.md).
5. **Asymmetric cost.** Extend [fully blind costs](nodes/proofs/pooled.md)
   to [partial feedback](nodes/proofs/feedback.md). For $1\le m\le n$,
   let $r=n-m$, $a=(m-K)^+$ and $h=\min(K,a)$. Let $y$ be the number
   of assignments to the second distinct relay in the initial $m$, capped
   at $h$. Candidate lower bounds are

$$\mathbb E D\ge p(a-y),\qquad
\mathbb E F\ge pn+(1-p)\left(y+r\mathbf 1_{y>0}\right).$$

A candidate sends $m-y$ to A, then $y$ to B, then uses the working
relay. If B is blocked, the first assignment to B starts retries
throughout the revealed suffix. Check the two endpoint plans $y=0,h$
by enumeration, then try to prove that the smaller pooled cost is
optimal even with private randomization. This is a conjecture.

### First-cycle paired test design for questions 2–4

Freeze two predictions from the [archive](scripts/experiments/network-results.json)
before collecting held-out data. At block size one and zero report age
pressure wins both comparisons on complementary links. On strong A it
loses fewer packets but spends more per delivery. Use fresh exogenous
traces, common arrival and link-by-time draws including unused links, and
balanced initial tie choices. A pilot could start with 30 independent
trace pairs per profile. Randomize execution order on hardware.

For each unique packet count generation, admission, rejection or eviction,
ACKs, retry exhaustion, observed reports, decisions, control traffic,
sink delivery and final residence. Reconcile generated packets with
deliveries, disjoint losses and residents. Prespecify a measurement
window and a separate recovery window. Use ratios of pooled counts.
Resample whole trace pairs to form simultaneous intervals for pressure
minus tree on drops per offer and attempts per unique delivery. Both upper
limits must be below zero to support both improvements. A wholly positive
interval contradicts that predicted gain. A zero-crossing interval is
inconclusive. Cost is undefined when there are no deliveries.

## Completed work

The [five examples](anchors/ANCHORS.md) seeded the following portfolio.
The scores below are those at entry. The next cycle keeps each result
as a regression test.

| Selected question | Score | Initial budget | Result |
|---|---:|---:|---|
| Stale assignment and fresh occupancy | 14 | 2 | [Two relays](nodes/sea/relays.md) |
| Failure prefix and final admission | 13 | 2 | [Sharp bypass threshold](nodes/direct/first-hit.md) |
| Withholding and admission | 12 | 2 | [One queue](nodes/proofs/one-queue.md) |
| Matched simulation with reports of different ages | 11 | 2 | [Diamond network](nodes/hybrid/network.md) |
| Shared decisions before later feedback | 14 | 3 | [Delay floor](nodes/proofs/feedback.md) |
| Differential forwarding in tandem buffers | 14 | 2 | [Usable storage](nodes/proofs/storage.md) |
| Markov switching after lost ACKs | 14 | 2 | [Capacity two](nodes/proofs/flips.md) |
| Response time with local updates and a margin | 13 | 2 | [Estimator](nodes/hybrid/estimator.md) |
| History under independent fair interference | 14 | 2 | [Equal laws](nodes/sea/information.md) |
| Arbitrary capacities and Markov flips | 13 | 2 | [Complete ordering](nodes/proofs/general-order.md) |
| Held packets and recovery probes | 13 | 2 | [Recovery](nodes/hybrid/recovery.md) |

## Cycle 2 admissions for graph generalization

For this cycle, the main question is which routing bounds hold independently of topology or policy. Scores add unification, blocker removal and falsifiability, then subtract redundancy. Each component is 1 to 5. The admission threshold is 11.

| Candidate | Score | Route | Budget |
|---|---|---|---:|
| Saturation, recovery and repeated service on any finite directed graph | 5+5+5−1 = 14 | S1 | 3 |
| Delayed choices with arbitrary correlated outages and heterogeneous capacities | 5+5+5−1 = 14 | S1 | 3 |
| A family with an unbounded gap on both metrics | 5+4+5−1 = 13 | SD | 2 |
| Remove the time separation and admission guarantees | 4+5+5−1 = 13 | SD | 2 |
| Work accounting with cycles, detours and arbitrary graph distances | 5+4+5−2 = 12 | S1 | 2 |

Keep the original models and the complete drain as special benchmarks. Separate a capacity guard at the receiver from sending into a full relay and losing the packet after an acknowledgment.

### Graph consequences selected after the saturation proof

| Candidate | Score | Route | Budget |
|---|---|---|---:|
| Recover every stable input from two extremal probes, even for an arbitrary sequence of sources and exit sets | 5+5+5−1 = 14 | S1 | 2 |
| Express service in terms of shortest distances, including the marginal value of another slot per node | 5+5+5−1 = 14 | S1 | 3 |
| Determine whether a single added slot can unblock an unbounded amount of service and prove monotonicity | 5+4+5−1 = 13 | SD | 2 |

### Multi-source extension after the endpoint theorem

| Candidate | Score | Route | Budget |
|---|---|---|---:|
| Every subset of sources obeys a common saturation bound. Test submodularity and greedy priority schedules. | 5+5+5−1 = 14 | S1 | 3 |
| Generalize the original BCP gradient example to arbitrary timed offers and temporary service restrictions | 5+5+5−1 = 14 | S1 | 2 |
| Exact feasible integer demands under adversarial transfer order, with adaptive selection of the next source | 5+5+5−1 = 14 | S1 | 3 |
| Minimum rejected demand over all source choices, via maximum excess over a subset rank | 5+5+5−1 = 14 | S1 | 2 |
| Test expressiveness on bipartite graphs. Can one neighbor set per source realize any coverage rank after accounting for one local slot? | 5+4+5−1 = 13 | S1 | 2 |
| Construct an executable certificate, including an adaptive order and an overloaded subset for a user-supplied graph | 5+4+5−1 = 13 | SD | 2 |

### Further consequences of the admission theorem

| Candidate | Score | Route | Budget |
|---|---|---|---:|
| Sharp guarantee without control of request order, and its failure without settlement | 5+5+5−1 = 14 | SD | 2 |
| Recover a quantitative bound for early refusals via residual reachable space | 5+4+5−1 = 13 | S1 | 2 |
| One feasible finite selection optimal at every priority threshold | 5+4+5−1 = 13 | SD | 2 |
| Replace subset enumeration with a grouped flow network and residual search | 5+5+5−1 = 14 | SD | 2 |

## Cycle 3 selections for general controllers

A remote node can optimize over every path and exploit the known
interference law. The question is what it can infer before its decisions
take effect. The next tests extend earlier items 1, 4 and 6 and the
[observation comparison](nodes/sea/information.md) to unequal timestamps.
The priorities below use the same four-component rubric.

| Test | Score | Route | Budget |
|---|---|---|---:|
| Timestamped telemetry, control distances and the last usable sample | 5+5+5−1 = 14 | S1 | 3 |
| Finite observation classes, universal routing cost and strict value of local information | 5+5+5−1 = 14 | S1 | 3 |
| Exact hidden-state prediction error at each age, including fresh correlated measurements | 5+5+5−1 = 14 | S1 | 3 |
| Transfer the error floor to finite drops and attempts on a congested cut | 5+5+5−1 = 14 | S1 | 3 |
| Optimal packet decisions and exact state enumeration against a local ACK rule | 5+5+4−1 = 13 | SD | 2 |
| Posterior path prices, delayed edge use and geometry of competing paths | 5+4+5−1 = 13 | SD + S1 | 2 |
| How much can a few returning acknowledgments reveal under joint shocks? | 5+4+5−1 = 13 | SD | 2 |
| Attack scalar age rules, hidden-state leakage and universal dominance claims | 5+4+5−1 = 13 | S3 | 2 |
| Can one hidden most recent transition force strict overflow even below the mean-error threshold? Compare every policy on the full tree at capacities near the horizon. | 5+5+5−1 = 14 | S1 | 3 |
