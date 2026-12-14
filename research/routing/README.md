# How long can old link reports beat live queues?

**An optimal routing controller can win in a stable network and lose on every one of three measures when interference changes often.** In this model a single local rule delivers more packets, loses fewer packets to full relay queues and spends fewer data transmissions per delivered packet. The result survives giving the held controller the entire past, including the true queues and every previous link state.

[Start with the model and proofs](causeways/epochs.md) · [Run a comparison](nodes/proofs/compare.md) · [Research index](INDEX.md) · [Open questions](FRONTIER.md)

## A concrete comparison

Three relays each have one buffer place. An epoch is three offers under one pattern of working exits. The remote controller chooses one route per epoch. The local sender can act on the queue vector before each offer. **Both lose one offer on every route change.** The exit pattern is copied with probability $p$, otherwise independently redrawn from the same joint distribution. Each individual exit works half the time throughout the family. This changes predictability while holding marginal availability fixed.

For 96 offers, $p=1/2$ and link reports aged one, two and three epochs, the [exact calculation](nodes/proofs/compare.md) gives the following expectations. The last column gives the best held result separately for each objective.

| Measure | One local rule | Best held result |
|---|---:|---:|
| Packets delivered | **85.05** | 67.79 |
| Relay tail drops | **1.96** | 14.57 |
| Data attempts per delivery | **3.182** | 3.515 |

Attempts per delivery is the ratio of mean attempts to mean deliveries. The local rule spends more transmissions in total and delivers more. It does not observe the link mask. It stays when its installed relay is empty. When that relay is full it prefers an empty one most recently seen working. The [precise update](nodes/proofs/queue-epochs.md) needs only a list of three labels.

## Three results that go beyond the example

**1. Simultaneous advantage.** The [same rule wins all three measures](nodes/proofs/efficiency.md) at every horizon for $p\le1/4$, and from 32 epochs on for $p\le1/2$. Those are sufficient ranges against any held policy blind to a new draw. For the three specified report ages and $p=1/2$, the exact answer is **four epochs or more**. At shorter horizons, a held policy can spend fewer attempts per delivery.

**2. An exact change of winner.** Optimize delivery in both classes. With any fixed positive integer report ages and $E\ge2$ epochs, [exactly one copy probability](nodes/proofs/segments.md) ties the optima. For fixed ages the critical redraw probability is of order $1/E$. Slow interference can eventually favor local control if the run is long enough. At $p=1$ the reported network is frozen and the held controller wins. The chart uses the **redraw** probability $1-p$.

![Expected losses cross once at each horizon. The critical redraw rate falls from 5.409 percent to 0.115 percent in the plotted cases.](epochs.svg)

**3. Which information matters.** On a [directed control graph](nodes/proofs/visibility.md), a reversal with raw delayed reports requires an initial bit for the installed relay and one for either alternative. If a single dated message is encoded, three possible values can suffice and two cannot. A [finite summary of earlier reports](nodes/proofs/epoch-memory.md) can be optimal even when no fixed window of recent reports is enough.

For [any number of parallel relays](nodes/sea/lanes.md), arbitrary dependence among exits and holds of length $L\ge2$, the optimal loss gap per offer is within $m/L$ of the minimum expected fraction of commands that choose a blocked relay while another works. Here $m$ is the relay count. This estimate quantifies the cost of committing to a path when fresh information is unavailable.

## Scope and verification

These are finite-buffer models motivated by backpressure routing. The numerical thresholds use a specific interference law, parallel exits, no charge for telemetry and a reliable final drain. The arguments do not identify a universal winner across networks, reproduce field measurements or verify a deployed BCP or CTP implementation. A remote controller allowed to [delegate current local decisions](nodes/proofs/programs-feedback.md) belongs to a different class.

From the `research/routing` directory use Python 3.12 and Lean 4.19.0 with Lake. The experiments use the Python standard library.

```sh
python3 scripts/experiments/compare_epochs.py --epochs 32 --copy 1/2
python3 scripts/experiments/horizon.py 3 10 32
python3 scripts/verify.py --clean
```

The [formal entry](lean/Causeway/Epochs.lean) proves the comparison for individual redraw schedules and the rational odds step for optimized programs. The [joint guarantee](nodes/proofs/efficiency.md) uses exact integer computations for finite tables with a Lean proof of their propagation. The end-to-end theorems also use paper arguments, including the interpretation of queue observations and the coupling of old reports. See [the audit](nodes/oracles/epochs-audit.md) and [verification receipt](.rising-sea/verification.json) for 1,293 public Lean declarations and 35 replay commands.

[Previous controller results and background](cycle-three.md) · [Storage and admission on graphs](cycle-two.md) · [First routing comparisons](cycle-one.md) · [Reusable results](HOOKS.md)
