# Next research questions

[Main result](README.md) · [Research index](INDEX.md) · [Reusable results](HOOKS.md) · [Checkpoint](.rising-sea/state.json)

**The next test should carry queued packets and estimates through two outages.**
The complete drain in the finite burst proofs is an explicit assumption.
A pressure rule may never send the last few packets by itself. This matters
most at low load, when no arrival will trigger another transmission.

Each score adds unification, blocker removal and falsifiability, then
subtracts redundancy. Each component ranges from 1 to 5. The admission
threshold is 11. Budget counts permitted revisions of an abstraction.
All five questions are open. No checked theorem has outstanding proof gaps.

| Rank | Question | Score | Route | Budget |
|---:|---|---|---|---:|
| 1 | Do both gains persist under the actual recovery rule? | 5+5+5−1 = 14 | S1 | 3 |
| 2 | For how many assignments are the two outages indistinguishable? | 5+5+4−1 = 13 | SD | 2 |
| 3 | What changes when service, probes and retries compete for airtime? | 5+5+4−1 = 13 | S1 | 3 |
| 4 | Which modeled decisions match the packet-level implementations? | 5+5+3−1 = 12 | SD | 2 |
| 5 | What is the optimal pooled cost with asymmetric priors and delayed feedback? | 4+4+5−2 = 11 | S1 | 2 |

## Tests that could change the answer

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

## Paired test design for questions 2–4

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
