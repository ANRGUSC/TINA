---
id: "causeway-routing"
title: "When does backpressure win on both metrics?"
state: "S8"
track: "causeway"
status: "verified"
branch_budget_remaining: null
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-storage", "refuted-buffer", "proof-feedback", "proof-order", "sea-information", "proof-one-queue", "hybrid-recovery", "oracle-recovery"]
enables: ["oracle-cold"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/Storage.lean", "theorems": ["Tandem.both_iff", "Tandem.twenty_one", "Tandem.small_source"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/Delay.lean", "theorems": ["Relay.Delay.pinned_iff", "Relay.Delay.both_iff"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Order.lean", "theorems": ["Routing.Markov.capacity_crossover"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Information.lean", "theorems": ["Routing.Information.distribution", "Observation.retain_live"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/tandem.py", "command": "python scripts/experiments/tandem.py", "last_exit_code": 0}]}
extension_hooks: []
---

# When does backpressure win on both metrics?

A radio can save an attempt by waiting out a bad slot. Saving a packet
requires something more. It must change where a packet can wait, which
future successful service it can reach, or the service process itself.
Here are three ways to make that distinction precise. Each comparison is
a separate finite model.

**Measurement.** Buffer capacities and burst lengths are positive integers.
$D$ counts arrivals rejected at a full queue anywhere.
$Y$ counts packets delivered to the sink. $T$ counts all data attempts,
including failed attempts and work on subsequently rejected packets. Each
burst starts empty. After the offers end, recover the links and flush every
resident reliably without new traffic. Then $Y=n-D$. Use $T/Y$, or
$\mathbb E T/\mathbb E Y$ for random bursts, with positive deliveries.
The simulation discussed below has a different endpoint and reports residents.

## 1. The same route can use different amounts of storage

Take a source with $S$ places and a relay with $K$, both positive.
There is only one route. During an $n$-slot outage on the last hop,
one packet arrives at the source each slot. It can then send one to the relay.
A successful first hop consumes a transmission even if the receiver discards
the packet. The nonempty relay can make one unsuccessful attempt per slot.
The eager tree sends and retries whenever possible. The pressure rule
sends when the source backlog after admission exceeds the relay backlog
by **more** than a nonnegative integer hop penalty $H$. Allow any pattern
of relay retries for pressure. Both rules release their gates on recovery.

$$M=\min(S,K+H)+\min(K,(S-H)^+).$$

The tree loses $(n-K)^+$ packets. Pressure loses $(n-M)^+$.
**Both metrics strictly improve exactly when $n>K$ and $M>K$.**
Here $x^+=\max(x,0)$. This holds even if every nonempty relay retries
throughout the outage.

Why? The differential keeps the source at most $H$ ahead of the relay
after each slot. A relay cannot grow past $(S-H)^+$. The two occupancies
increase in sum until they reach $M$. For $Y>K$, pressure's attempts
are at most $Y+2n$ while the tree spends $K+2n$. Dividing proves the
strict ratio comparison. Only the comparisons after clearing both queues
include all the downstream work pressure postponed.

For $S=K=11,H=2,n=21$, every nonempty relay tries every slot.

| Policy | Source drops | Relay drops | Delivered | All attempts | Attempts per delivery |
|---|---:|---:|---:|---:|---:|
| Eager | 0 | 10 | 11 | 53 | 4.818 |
| Pressure | 1 | 0 | 20 | 59 | 2.950 |

At recovery the pressure system has 11 upstream and nine downstream.
The extra six raw attempts accompany nine extra deliveries. At $S=1$,
$K=3,H=0,n=4$, with the same always-retry rule, pressure loses on both metrics.
See [Storage.lean](../lean/Causeway/Storage.lean), `Tandem.both_iff`,
`twenty_one` and `small_source`, and the
[packet-by-packet replay](../scripts/experiments/tandem.py).

## 2. How late is too late to change a parent?

Consider a different topology. Two initially empty relays each have $K$
places. One is blocked throughout $n$ assignments. The working one clears
each arrival immediately. The blocked one retries every slot once nonempty.
There is one reliable first-hop assignment before relay service each slot.
Let $p\le1/2$ be the conditional probability that the preferred relay A
is blocked, given the old information. Probabilities in Lean use integer
weights $p=a/(a+b)$, $0\le a\le b$ and $a+b>0$. A fresh sender sees the two queue lengths after prior service,
chooses the shorter and breaks ties toward A. The first assignment tells
it whether A is blocked. No packet is dropped and its pooled cost is $2+p$.

Fix $0\le m\le n$, the number of assignments made **before the sender can distinguish
the two outages**. This is a shared decision prefix, not a report timestamp.
Afterward allow even exact knowledge of the blocked
relay, for any number of additional assignments.

| Before feedback | Best possible expected drops | Fresh beats all on both iff |
|---|---:|---|
| Always A | $p(m-K)^+$ | $p>0$ and $m>K$ |
| Any identical sequence across worlds | $p(m-2K)^+$ | $p>0$ and $m>2K$ |

Assigning $x$ of the first $m$ packets to A already costs
$p(x-K)^+ + (1-p)(m-x-K)^+$ expected drops. The minimum is attained by
filling B with up to $K$ and putting any excess on A. No later decision
can restore a lost packet. For $m\ge1$ the first packet is blocked with
probability at least $p$, costing $n$ retries when it is. Thus the
competitor pays at least $1+n(1+p)/(n-\mathbb E D)$ per delivery.
These are [Delay.lean](../lean/Causeway/Delay.lean),
`Relay.Delay.pinned_iff` and `both_iff`. With $K=2$ and a fair hidden
outage, four blind assignments can split two and two without loss. Five
cost at least half a drop in expectation, even with perfect later feedback.

## 3. Faster changes can reverse the result

Return to one buffer of capacity $K$, with one arrival before each
transmission. Exactly one of two links is up. Its initial identity is
uniform and it flips independently with probability $q=f/(s+f)$ per transition for integer weights $s,f\ge0$, $s+f>0$.
Both senders start on A. One stays there. The other switches links after
a failure, which selects the previously working link.

For $L$ offers, drops equal the positive part of failures through slot
$L-1$ minus $K-1$, and $T=Y+F$ where $F$ counts failures. The switcher
averages $1/2+(L-1)q$ failures versus $L/2$ for fixed A.

For $L\ge3$ offers and $1\le K<L$, [Order.lean](../lean/Sea/Order.lean),
`Routing.Markov.capacity_crossover`, gives a strict win on both metrics
for switching if $q<1/2$, equality at $1/2$ and a strict loss above $1/2$.
A larger buffer eliminates drops once $K\ge L$. The cost comparison
persists for every capacity for $L\ge2$. The ordering follows by exchanging
the two weights on the next hit or miss after a failure, since extra misses
can only increase overflow. At $q=1/2$ every history-only policy required
to attempt each slot induces the same distribution of hit/failure words.
At each branch it only swaps two equally probable children.
[Information.lean](../lean/Sea/Information.lean) proves this for an
arbitrary function of the full past. If an observer receives all the same
live information plus old global data, it can reproduce a local rule
by ignoring the extra signal.

## What the models leave open

On a single queue with a common service trace, withholding can never
reduce drops. A held data-only ETX estimate receives no sample just
because the radio environment improved. In the fixed penalty-two example
a perfect ETX of one leaves two residents indefinitely when the queue starts
recovery with at least two packets, no more arrive and the gate stays active.
See [Recovery.lean](../lean/Hybrid/Recovery.lean), `Routing.Estimator.residue`.
New arrivals, changing neighbor backlogs, probes or a different drain
mechanism matter. The published BCP uses floating queues and CTP learns
from data. No binary or field trace is verified here. The held packets,
MAC acknowledgments, retry rules and timing of actual observations are
the next empirical questions.

## Reproduce

From the directory containing the [project overview](../README.md), use
Python 3.12 and Lean 4.19.0. Run `python3 scripts/verify.py --clean`.
The [checker](../scripts/verify.py) invokes Lake, the
[axiom audit](../lean/Audit/All.lean), the enumeration scripts and the
[network simulator](../scripts/experiments/network.py). The latter uses
a fixed observation window with residents counted separately.
The [endpoint check](../scripts/experiments/endpoints.py) measures the
sensitivity to a hypothetical reliable flush. To check the Lean results alone,
run `lake build` and `lake env lean Audit/All.lean` from the Lean project
directory. The [anchors](../anchors/scripts/anchors.py),
[exhaustive search](../scripts/experiments/falsify.py) and
[estimator tests](../scripts/experiments/estimator.py) are standalone.

## Connected nodes

- Uses [How much storage can backpressure actually use?](../nodes/proofs/storage.md)
- Uses [A positive differential always makes more space useful](../nodes/oracles/small-source.md)
- Uses [Sharp delay thresholds with arbitrary later feedback](../nodes/proofs/feedback.md)
- Uses [The flip threshold survives every finite buffer size](../nodes/proofs/general-order.md)
- Uses [Two limits on information advantages](../nodes/sea/information.md)
- Uses [Waiting alone cannot lower losses in a single queue](../nodes/proofs/one-queue.md)
- Uses [What wakes a held queue after interference clears?](../nodes/hybrid/recovery.md)
- Uses [Independent recovery of all five anchors](../nodes/oracles/recovery.md)
- Enables [Independent build and reader review](../nodes/oracles/cold-read.md)
- [Research index](../INDEX.md)
