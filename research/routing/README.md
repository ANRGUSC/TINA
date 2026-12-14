# How much interference makes local routing pay?

**A held route can win more than twice as many runs and still deliver fewer packets overall.** The local sender sometimes pays an extra switch to find a working relay. When interference changes without warning, staying on a failing route can cost the remote sender several packets before the first report arrives.

[Start with the experiment and proof](causeways/rare.md) · [Earlier three-metric result](cycle-four.md) · [Index](INDEX.md) · [Next questions](FRONTIER.md)

## The comparison

Three relays have one buffer place each. A controller receives every dated exit report and chooses one relay for three consecutive packet offers. Its decisions can use the full history and the known model, including the remaining horizon. The local sender sees only queue occupancy and its own actions, and can react before each offer. Both lose one offer per route change.

The set of working exits is constant during each three-offer epoch. It is redrawn independently with probability $r$, otherwise copied. Every link works half the time. Redraws include repeats. This changes predictability while keeping marginal availability fixed.

For report ages of one, two and three epochs, let $E$ grow with $Er=1/8$. Using the **same** realizations for the two senders gives these [limiting outcomes](nodes/proofs/stability.md).

| Result of one run | Probability | Mean additional deliveries for the winner |
|---|---:|---:|
| Held route wins | 14.24% | 1.008 |
| Tie | 79.28% | 0 |
| Local queues win | 6.48% | 2.419 |

The local rule delivers **0.01337 more packets per run** on average. This is a small difference in total deliveries even on long runs. The probability of winning and the size of the win answer different questions. Here local priority starts A, B, C. Changing that order can change win probabilities without changing the mean.

![How the chance of winning and the size of the wins change with the expected number of redraws](rare.svg)

## Three results about delay

**1. A sharp threshold.** For [any fixed positive report ages](nodes/proofs/rare-general.md), the unique redraw probability $r_E$ that ties the optimal expected losses satisfies $Er_E\to c_*$. At ages $(1,2,3)$ the [certified bracket](nodes/hybrid/bracket.md) is

$$
 0.11517031396631258842<c_*<0.11517031396631258843,\qquad
 \left|r_E-\frac{c_*}E\right|<\frac{3}{8E^2}\quad(E\ge4).
$$

Below $r_E$ the held route wins in expectation. Above it the local class wins. The limit comes from [comparing all 1,470 actions across 490 states](nodes/hybrid/rare.md). A [second derivation](nodes/proofs/rare-held.md) explains the response to a single redraw in 28 settled states. [Independent finite calculations](nodes/oracles/rare.md) go through 1,600 epochs.

**2. A delay law.** With [equal ages](nodes/proofs/equal.md), each additional epoch of report age adds exactly $45c/32$ expected losses to the limiting gap at $r=c/E$. If the common age $d$ grows with $E$, the [critical probability](nodes/proofs/growing.md) is asymptotic to $1/(9Ed)$, even when $d$ exceeds the traffic horizon. When the installed route and one other have age $d$ but the third report is much older than $Ed$, the answer becomes $1/(15Ed)$. The [general formula for growing delays](nodes/proofs/slow.md) accounts for which relay starts installed and what the sender knew before traffic.

**3. What the mean hides.** At fixed ages and $r=c/E$ both loss fractions converge to the same [random fraction of time all exits are down](nodes/proofs/rare-law.md). Subtract those common losses and a difference of order one remains. At ages $(1,2,3)$ the [joint limiting distribution](nodes/proofs/stability.md) is the same for every held policy within a vanishing total expected loss of optimality, compared with the specified local rule, for $0\le c\le1/4$. At ages $(1,1,1)$ even two exact held optimizers with identical individual loss distributions can win different fractions of paired runs.

## Scope

These are results for a finite-buffer model motivated by backpressure routing. They concern total missed offers, including setup and tail drops. Telemetry has no airtime charge, each occupied relay gets an exit attempt after each offer and a final drain delivers all residents. Local queue feedback is available only to the local sender. A controller allowed to [delegate current local decisions](nodes/proofs/programs-feedback.md) belongs to a different class.

The numerical constants depend on the three-relay data topology and joint mask law. Field comparisons of BCP and CTP require measurements from those implementations. The [earlier cycle](cycle-four.md) separately compares tail drops and data attempts per delivery under faster interference. Whether an optimal controller can minimize both attempts per delivery and losses at a required delivery fraction is the [next question](FRONTIER.md).

## Verification and reuse

From `research/routing` with Python 3.12 and Lean 4.19.0 run

```sh
python3 scripts/experiments/rare_crossing.py
python3 scripts/experiments/stability.py
python3 scripts/verify.py --clean
```

[Lean](lean/Causeway/Rare.lean) checks packet examples, recurrences and supporting inequalities. The [endpoint arithmetic](lean/Hybrid/RareBracket.lean) and [report-weighted error propagation](lean/Sea/RareReports.lean) have separate formal checks. Exact Python calculations cover action enumeration and rational enclosures. The real limits, policy interpretation and probability couplings use written proofs. The clean run checked 1,402 public Lean results and 47 replay commands. See the [audit](nodes/oracles/rare-audit.md) and [verification receipt](.rising-sea/verification.json).

The [reusable research workflow](skills/rising-sea-research-engine/SKILL.md), [checkpoint](.rising-sea/state.json) and [general results](HOOKS.md) support a new cycle. Earlier work covers [three metrics](cycle-four.md), [controller information](cycle-three.md), [admission on graphs](cycle-two.md) and [initial routing comparisons](cycle-one.md).
