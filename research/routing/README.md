# When does a queue beat a collection tree?

**In one lossy diamond, the queue sender gains two separate advantages as links redraw more often.** It first uses fewer transmissions per delivery, then delivers more. In between, the tree controller delivers more packets at a higher price. Both hear the outcome of every data attempt they make. Both spend real transmission opportunities telling neighbours what they know.

[One packet through the estimator](causeways/tree.md) · [Exact crossover](nodes/proofs/tree-cross.md) · [Longer paired runs](nodes/oracles/tree-sweep.md) · [Source checks](nodes/oracles/tree-literature.md) · [Earlier remote comparison](cycle-ten.md) · [All results](INDEX.md)

![Two crossings in a seven-frame burst](tree.svg)

The horizontal axis changes **how often links redraw**, holding their possible success probabilities fixed. The figure covers one burst of eight offers. It averages over every possible observed transmission history. The tree controller also has lower mean delay among delivered packets throughout. This does not imply that it loses fewer packets. Stock at the deadline and drops at admission are counted separately.

**What breaks a universal threshold?** Keep each link's mean success probability and normalized autocorrelation. Narrow one exit's probability range from 5–95% to 45–55%. [Both crossings disappear](nodes/friction/tree-cross.md). The queue sender now wins on delivery and price at every redraw rate in this example. The amplitude of interference matters even when its timescale is fixed.

## Three senders and three delays

* A **remote controller** gets dated reports, optimizes a command and holds it for an epoch. Its service observations vary from no receipts to an aggregate departure count or a labelled outcome.
* A **tree controller** learns immediately from its own data acknowledgements (ACKs). A window of attempts, smoothing, a switching margin and a neighbour's last advertised cost determine when that information changes its parent.
* A **local queue sender** hears its own ACKs and acts on its backlog, the last advertised downstream backlog and an estimated link cost. Neighbours must transmit to be heard. A separate benchmark can observe all occupancies.

The [model](nodes/sea/tree-model.md) and [five examples](anchors/tree.md) start from the cycle-one integer estimator and packet simulator. They use reserved turns, finite FIFO buffers, lossy data and broadcasts, and a retry cap. These are controlled experiments. They do not measure deployed CTP or BCP.

## What the tree learns

| Question | Answer and scope |
|---|---|
| Can the tree be priced as a delayed remote controller? | [No pair of report ages works in general](nodes/friction/tree-lag.md). Even a remote controller that ignores its reports can beat the specified tree. On two symmetric lossy links the [best use of a fresh selected ACK plus age-two reports](nodes/proofs/tree-lag.md) falls strictly between ages one and two. A separate error term prices the tree's choices. |
| Can a backlog detect a service drop optimally? | [Only under additional conditions](nodes/proofs/tree-detect.md). For success dropping from 3/4 to 1/4 and mean good-link run length at least 20, worst conditional expected failures have optimum 7/3. One tuned integer window attains it. A [physical queue threshold](nodes/friction/tree-detect.md) spends five, with an unbounded ratio along a family of matched false-alarm rates. |
| How quickly does a cost reach a fork? | In a [three-hop example](nodes/proofs/tree-depth.md), resetting the timer cuts mean propagation from 79.48 to 43.56 frames. Only 5.55% of those reset reports arrive before an independent redraw with probability 1/8 per boundary. A separate two-node loop calculation accounts for attempts, retry exhaustion and hop-limit losses. |

## Why the failure counter matters

At one attempt per available turn a five-attempt window can finish quickly. A sender waiting for its estimate to improve may never finish another window. In the [retained-counter model](nodes/proofs/tree-silence.md), sufficiently many failed attempts make the exit cost exceed what even a full queue will pay. Without independent refresh, a finite cut of these exits has **finite expected lifetime deliveries** whenever the conditional chance of failure is uniformly positive. A fixed failure sample and enough buffer space restore positive long-run service under the stated observation assumptions. Periodic compulsory attempts are another remedy.

The table uses six paired seeds, 16 minutes of traffic per seed, 32 frames per second, independent link clocks, 16 places per queue and 30 attempts per hop. Delay counts frames for delivered packets only. Both queue variants use the same five-attempt window. They differ only in how they close a window with no successes. The [settings and full map](nodes/oracles/tree-sweep.md) separate the paper from the pinned TinyOS source.

| Mean redraw | Policy | Deliveries per frame | Transmissions per delivery | Mean delay |
|---|---|---:|---:|---:|
| 1 second | Tree | .4845 | 4.253 | 41.6 |
| | Queue, retain | .0052 | 50.784 | 22.9 |
| | Queue, clear | .7074 | 3.699 | 44.5 |
| 1 minute | Tree | .6649 | 3.160 | 15.6 |
| | Queue, retain | .0913 | 4.888 | 21.0 |
| | Queue, clear | .7285 | 3.380 | 30.9 |

In the [Tutornet interference experiment, Fig. 10](https://www2.cs.uh.edu/~gnawali/papers/routesipsn2010.pdf#page=9), BCP kept higher delivery during repeated 10-second interference bursts. Rapid local response and the cost of repairing a tree are plausible contributors. A permanently silent queue would contradict that sustained service. The experiment here assigns a particular estimator to the queue sender and omits BCP's floating queues, null packets and opportunistic overhearing. The [CTP parent-removal test, §6.8](https://www2.cs.uh.edu/~gnawali/papers/ctpsensys2009.pdf#page=10) also demonstrates rapid local recovery. Waiting for a new beacon is unnecessary if a cached alternative already looks good.

## What changed for remote control and queue-only feedback?

These five results have their own assumptions. The queue-only comparison deliberately hides data ACKs. Its automatic retries have no cap.

* **Paths.** [Two unbuffered two-link paths](nodes/proofs/tree-ack.md) with independently redrawing fair links and delayed selected receipts have optimal limiting rate $1/4+(9e^{-\delta}+3e^{-2\delta})/64$ at scaled delay $\delta$. Even the complete history of both path outcomes loses information about the failed links.
* **Buffers.** [A fixed-rate calculation](nodes/proofs/tree-fix.md) distinguishes opportunities from deliveries. On a conflict star a total departure count recovers the rate and price at capacity of one-epoch leaf reports. This holds on both clock models at the tested parameters.
* **Learning.** [Parallel routes](nodes/proofs/tree-rate.md) give linear or square-root costs in redraw probability, depending on the reward law and delay. [Old reports plus recent receipts](nodes/friction/tree-rate.md) can beat either alone.
* **Scale.** Across $d$ independent two-link routes with unit relays, the [occupancy-only rate gap](nodes/proofs/tree-clk.md) has order $d^{-1/2}+r^{1/3}$ once $Er\ge1$ over $E$ epochs. A construction pays airtime for three readings per probe. In the stated many-route traffic limit the price premium over live masks at floor $1-\varepsilon$ grows as $\varepsilon^{-2}$.
* **Interference.** For unbuffered independent-set scheduling with full support, [delay is free](nodes/direct/tree-hard.md) exactly when every connected component has at most one stale vertex. Testing this takes linear time. Computing the exact rate is #P-hard even on bipartite graphs.

## Reproduce the work

From `research/routing` with Python 3.10 or newer and Lean 4.19, run

```sh
python anchors/scripts/tree_anchors.py
python scripts/experiments/tree_cross.py
python scripts/experiments/tree_sweep.py --full
uv run python scripts/verify.py --clean
```

The [audit](nodes/oracles/tree-audit.md) separates Lean theorems, exact Python enumeration, paired simulations and written proofs. The [local](nodes/oracles/tree-oracle.md) and [remote](nodes/oracles/tree-remote.md) checks independently reconstruct selected calculations. All comparisons carry the assumptions of their linked results. No priority claim is made.

[Standing targets](TARGETS.md) · [Next questions](FRONTIER.md) · [Verification receipt](.rising-sea/verification.json) · [Reusable lemmas](HOOKS.md) · [Checkpoint](.rising-sea/state.json) · [Cycle ten](cycle-ten.md)
