# When does backpressure beat a collection tree?

**The useful threshold counts how many packets are committed before feedback can change the decision.** In one model that threshold is the full capacity of one relay. A sender allowed to split traffic can double the threshold. In a second model, a sender needs no alternative route at all. Backpressure wins by keeping upstream storage in use. Rapid link changes alone do not guarantee either advantage.

[Three proofs in plain language](causeways/routing.md) · [Research index](INDEX.md) · [Simulation results](nodes/hybrid/network.md) · [Open questions](FRONTIER.md)

## A result on one route

One packet arrives per slot for 21 slots. The last hop is down throughout.
Source and relay each have 11 places. The first hop works and is acknowledged
even if the relay rejects the arrival. The eager sender forwards immediately.
The pressure sender forwards if its backlog after admission exceeds the relay
backlog by more than two. In both runs the relay retries whenever nonempty.
After the outage, release the gate and deliver every resident reliably.

| Rule | Source and relay at recovery | Tail drops | Delivered | Data attempts | Attempts per delivery |
|---|---|---:|---:|---:|---:|
| Eager tree | 0 and 11 | 10 | 11 | 53 | 4.818 |
| Differential backlog | 11 and 9 | 1 | 20 | 59 | 2.950 |

Pressure spent six extra attempts to deliver nine additional packets. This
example isolates the value of storage. It needs neither a path change nor
an ETX estimate that falls when interference clears. The
[Lean proof](lean/Causeway/Storage.lean), `Tandem.both_iff`, covers every
positive source and relay capacity and every nonnegative integer penalty.
It also identifies when pressure wastes too much of the available space.

## What is settled in the models?

| Question | Result and boundaries |
|---|---|
| Can waiting save packets by itself? | [One queue](nodes/proofs/one-queue.md) with fixed service opportunities and no retry discard cannot reduce drops by withholding. Skipping only failed attempts saves work with exactly the same losses. |
| What if a good bypass exists? | If a persistent outage lasts $L$ slots and a switch follows $d$ failures, [both measures improve](nodes/direct/first-hit.md) exactly when $L>K$ and $d+1<L$ for capacity $K$. A first success in the final slot is too late for the last admission. |
| When does stale information force a loss? | In the [two-relay model](nodes/proofs/feedback.md), let $m$ be the number of assignments before observations can distinguish the two outage states. For a positive probability that the preferred relay is blocked, fresh queue information strictly beats every pinned policy on both metrics iff $m>K$. Allow an arbitrary shared prefix and the threshold becomes $m>2K$. Perfect later feedback is allowed. |
| Can efficiency improve before overflow? | [Yes](nodes/proofs/pooled.md). For fully uninformed assignments even private randomization cannot match fresh cost once $n>K$. A split can still match fresh losses through $2K$. |
| Is greater volatility enough? | [No](nodes/proofs/general-order.md). With one of two links up and independent flip probability $q$, switching after a missing ACK wins both iff $q<1/2$, ties at $1/2$ and loses above it for $L\ge3$ and $1\le K<L$. At the fair independent boundary, [every rule using only history](nodes/sea/information.md) and attempting each slot induces the same hit and miss distribution. |
| Can a sender react slowly despite receiving ACKs? | [Yes](nodes/hybrid/estimator.md). In a specified estimator example a parent margin delays switching from one failure to six. Removing the margin reverses both rankings at capacity three. |
| Does physical recovery automatically clear pressure? | [No](nodes/hybrid/recovery.md). A data-only estimate receives no new sample while held. With perfect ETX, a positive-weight gate with penalty two can still leave two residents. |

The burst models use tail rejection and count all data attempts, including
failures and transmissions of packets later lost. The cost is total attempts
divided by sink deliveries, or $\mathbb E[T]/\mathbb E[Y]$ for random bursts.
This differs from the mean of per-run ratios. Probabilities use exact finite
integer weights. The models have distinct information and service assumptions.
Their thresholds are specific to those assumptions.

## What the simulator adds

The [paired packet simulator](scripts/experiments/network.py) uses local ACK
feedback in every rule. It replays 1,728 runs over 12 paired seeds, three
channel profiles, four time patterns, three report ages and four policies.
The [archive](scripts/experiments/network-results.json) includes every
run. It counts residents separately at the observation boundary.

* Under rapidly shuffled complementary links and current reports, pressure
  drops 0.373% at 3.024 attempts per delivery. The tree with a parent
  switch margin drops 29.838% at 3.472. Pressure has **20,000 more failed
  attempts** and avoids **20,877 relay rejections after a successful hop**.
* Preserve the times when the better exit changes, but improve A's weak
  state. Pressure still drops less, 0.039% versus 0.767%, yet now costs
  more, 2.137 versus 2.113. Giving both report streams 32 frames of delay
  makes the tree win both comparisons in this profile.
* The [work accounting proof](nodes/proofs/attempts.md) distinguishes failed
  attempts, successful work later discarded and unfinished work. In two of
  180 pooled comparisons an idealized flush changes which rule has lower cost.

These are deterministic checks of synthetic cases. The tuning and physical
assumptions appear in the [network design](nodes/hybrid/network.md). They
do not estimate an effect size for a deployed network.

## How this extends TINA

The [TINA v3 manuscript](https://github.com/ANRGUSC/TINA/blob/fb39d6f615e823e8fa8d620932bdaad3f6a18ab7/submissions/arxiv-v3/main-v3.tex)
compares local and delayed observations under a quadratic objective with
exogenous state. Its crossover depends on age relative to correlation
time. A routing decision changes the next backlog, possible ACKs and
future information. The derivations here start from packet transitions
and make no use of the quadratic crossover as a queueing theorem. A
controller retaining every live local observation can always emulate the
local rule and ignore extra old information. See `Observation.retain_live`
in [Information.lean](lean/Sea/Information.lean).

[Backpressure Collection Protocol (BCP), Moeller et al., IPSN 2010, §§4–5](https://anrg.usc.edu/www/papers/IPSN10_Moeller_Sridharan_Krishnamachari_Gnawali.pdf)
uses differential backlog, link quality and a holding decision. Its floating
queue and LIFO eviction of the oldest real packet differ from these tail-drop
models. [Collection Tree Protocol (CTP), Gnawali et al., SenSys 2009, §§3–4 and 6.8](https://geometry.stanford.edu/lgl_2024/papers/gfjml-ctp-09/gfjml-ctp-09.pdf)
combines local feedback with advertised path costs and adaptive beacons.
In CTP's parent-removal experiment, a node switched in 325 ms after
12 transmissions, even with eight-minute beacons. A report's age need
not equal the duration of a bad decision.

BCP §5.3 reports 88–96% versus 55–84% delivery in 30-second windows under
a periodic interferer active for 10 seconds and quiet for 20. That
experiment offers a second mechanism worth testing, namely repeated tree
repair. The published aggregates do not separate tail rejection, route
repair and retry discard. The models here do not certify either TinyOS
implementation. The
[field explanation](nodes/friction/attribution.md) remains a testable
hypothesis.

## Reproduce the results

From this directory with Python 3.12 and Lean 4.19.0 available through
Lake or Elan, run the following. The project uses only the Python standard
library and Lean Std. No manuscript build, radio hardware, external dataset
or mathlib download is needed.

```sh
python3 scripts/verify.py --clean
```

The [driver](scripts/verify.py) builds Lean, audits 199 public theorem and
lemma declarations, rejects proof placeholders and unexpected axioms,
runs six experiment checks and validates the research graph.
Compare the result with the [verification record](.rising-sea/verification.json).
The [independent review](nodes/oracles/cold-read.md) explains the additional
checks and their scope. For just the formal project run the following.

```sh
cd lean
lake build
lake env lean -DwarningAsError=true Audit/All.lean
```

This directory is self-contained. The existing TINA manuscripts,
numerical archives and Lean projects keep their original toolchains.
