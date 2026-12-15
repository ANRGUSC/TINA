---
id: "oracle-tree-sweep"
title: "When the queue stops sampling its own route"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: null
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["anchor-tree", "oracle-tree-literature"]
enables: ["proof-tree-cross", "proof-tree-silence", "oracle-tree-oracle", "oracle-tree-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/tree_sweep.py", "command": "python scripts/experiments/tree_sweep.py", "last_exit_code": 0}]}
extension_hooks: []
---

# When the queue stops sampling its own route

**Target 3, rungs 1, 5 and 6.** The two opposite [anchor](../../anchors/tree.md) rankings recur on new tapes. They turn on a feedback problem. A queue sender can wait because a relay looks too expensive, then never collect the acknowledgement that could change that estimate. With a bounded failure sample the ranking can reverse at the same window, beacon period, load and channel law. These are finite runs of the [local radio model](../sea/tree-model.md). They do not locate a universal threshold.

## Pairing and units

Use two relays, each with a separate turn after the source in every frame of $1/32$ s. Each entrance has success probabilities $(.85,.98)$ and each exit $(.02,.98)$. Initial and fresh states are independent fair bits. A mean redraw interval $M$ frames means a fixed redraw probability $1/M$ per boundary, even when a redraw repeats the state. Each link has its own clock unless one common flag is specified. Conditional on these probabilities the potential attempts use independent draws, including reverse receptions with the corresponding entrance probability. Every comparison within a cell reuses the arrivals, states and potential outcomes by frame and edge.

Both senders learn the immediate ACK of each attempted data transmission, including failures, and no other data outcomes. Relay broadcasts cost a full turn even when lost. A successful broadcast reaches the source one frame later. The tree hears a route cost. The local queue sender hears a backlog. The free comparison sees all current queues and sends no beacons. There are no remote reports.

One packet is offered with probability .95 per frame. Each FIFO holds 16 packets and each hop allows 30 attempts per packet, including the first. Starting empty, stop without draining. **Rate** is deliveries per frame, **price** is data plus control transmissions per delivery and **delay** is mean frames from birth through delivery inclusive, among deliveries only. Pool counts before dividing. **Stock** is the mean number still resident across the three buffers at the end. The [script](../../scripts/experiments/tree_sweep.py) also reports the pooled 95th delay percentile, offered traffic, losses to full buffers, exhausted retry budgets and control losses.

Seeds 101–112 were set aside before running this grid, separate from anchors 1–12 and exploratory seeds 201–202. Use the seed for the radio and control streams as in the simulator, preferring A on even seeds and B on odd seeds. Short runs last 2,048 frames (64 s). Longer tests continue seeds 101–106. Overlapping horizons, policies and grid cells reuse randomness. Count signs across paired seeds, never across frames as independent samples.

## The paired crossing

The tree T uses the pinned $W=5$, retained failures, gain .1, three-position beacon window and strict 15-tenths margin. It advertises once in the latter half of each interval, doubling from 4 to 16,000 frames, with the model's experimental reset at a change of at least 20 tenths. The local queue Q shares the estimator, uses $V=2$ and broadcasts every eight frames without jitter. Each performance entry gives **rate, price, delay** in that order. Wins count seeds where one sender strictly wins on **both** rate and price. The remaining seeds split or tie. Stops certify permanent data silence at the horizon.

| Mean redraw | T | Q | Stock T / Q | Wins T / Q | Q stops / 12 |
|---|---|---|---:|---:|---:|
| 1 frame | .5034, 4.001, 44.4 | .8595, 3.405, 39.3 | 28.4 / 34.8 | 0 / 12 | 0 |
| 2 frames | .5073, 4.001, 44.0 | .2349, 4.351, 49.0 | 28.2 / 46.1 | 8 / 1 | 11 |
| 4 frames | .4972, 4.145, 44.2 | .0436, 9.332, 30.8 | 26.9 / 45.4 | 12 / 0 | 12 |
| 8 frames | .5205, 4.067, 40.9 | .0432, 9.282, 30.1 | 26.4 / 47.3 | 12 / 0 | 12 |
| 1 s | .5223, 4.118, 37.3 | .0594, 7.101, 22.9 | 22.8 / 47.0 | 12 / 0 | 12 |
| 4 s | .4881, 4.646, 32.5 | .1534, 4.021, 20.8 | 25.9 / 47.4 | 8 / 1 | 12 |
| 10 s | .5601, 4.154, 26.8 | .2742, 3.182, 21.8 | 17.8 / 46.7 | 7 / 0 | 11 |
| 1 min | .6536, 3.534, 16.6 | .5345, 2.618, 20.6 | 11.3 / 37.1 | 3 / 1 | 6 |
| 2 min | .8369, 2.496, 10.6 | .7338, 2.461, 21.8 | 8.6 / 24.3 | 8 / 0 | 3 |

At $M=1$ Q avoids much of the relay overflow. T drops 9,967 packets at full relays, Q drops 307, out of 23,372 offers each. At $M=8$ the paired rate gap T minus Q ranges from .385 to .584. The paired price saving Q minus T ranges from .93 to 56.32. The last Q data transmission occurs by frame 426 (zero-based) in every run. At one minute these gaps range from −.077 to .638 and −21.67 to 584.95. A pooled price weights a productive run much more heavily than a run with one delivery. This is why even eight paired wins need not imply a pooled win.

**Why the queue cannot restart.** At each relay check $q_i\ge14$ and $10q_i\le2e_{iD}$. Check every cached and pending backlog report is at least 14 as well. The source's best possible numerator is $10(16-14)-2(10)=0$. Both relays also wait. Only attempts could update their exit estimates, while all future messages repeat high backlogs. This proves closure by induction. Requiring both exit estimates to reach 80, enough to block either relay even when full, detects only six of the twelve stops at eight frames. For the free rule use live backlogs in the same argument.

## Is it the window or the failure rule?

Keep the same independent tapes and T. Change **only** how Q handles a window with no successes. Qf samples 50 and clears the counters. With $W=5$ even a successful window samples at most 50, so the exit estimate stays at most 50 and this certificate cannot hold. Q1 additionally uses $W_q=1$ with the legacy rule. F and F1 give Q and Q1 free current queue information. Neither greedy policy solves an optimization problem. With free information there are also no inbound beacon samples.

| Mean redraw | Qf | Q1 | F | F1 |
|---|---|---|---|---|
| 8 frames | .7658, 3.589, 42.5 | .7720, 3.529, 41.4 | .0546, 3.152, 25.7 | .8267, 3.121, 36.8 |
| 1 s | .6955, 3.733, 42.9 | .7023, 3.653, 41.3 | .0773, 2.649, 18.7 | .7469, 3.164, 37.1 |
| 1 min | .6727, 3.634, 29.3 | .6770, 3.674, 29.0 | .4888, 2.130, 14.0 | .7004, 2.897, 22.2 |

At $M=8$ all twelve F runs stop. Qf wins both metrics over T in all twelve, even if the tree also switches to fixed failure samples (.5112, 3.956, 41.3). Retaining the failure count with $W=1$ still permits stalls. Giving credit solely to a shorter window would miss this distinction.

## Equal periods, unequal prices

Use the **same** periodic calendar at both senders and retain failures at both. The script checks equal counts of controls sent, lost and heard by seed. At $W=5,P=8$ the tree gives .4499, 4.771, 48.3 for $M=1$ and .4762, 4.718, 45.2 for $M=8$. Q is unchanged. The two anchor rankings thus repeat in all twelve held-out pairs at each endpoint.

Over the $3\times3$ grid of $W=1,5,16$ and $P=4,8,32$ frames, all nine pooled rows favour Q on rate and price at $M=1$, all favour the tree at $M=8$ and eight favour the tree at $M=32$. The exception at $M=32$ is $W=16,P=32$, where T delivers more and Q pays less. At $M=1920$ all nine split that way. At $M=2$ even the pooled price ordering along one row changes twice.

| $M=2,W=1$ | T | Q | Wins T / Q | Q stops / 12 |
|---|---|---|---:|---:|
| $P=4$ | .467, 5.224, 48.2 | .304, 4.802, 53.6 | 4 / 2 | 10 |
| $P=8$ | .533, 4.362, 43.3 | .206, 4.471, 47.7 | 7 / 0 | 12 |
| $P=32$ | .524, 4.040, 42.6 | .204, 3.775, 46.9 | 4 / 0 | 10 |

At the same $M=2,P=8$, increasing both windows to 16 gives Q both wins on eleven seeds and a single certified stop. None of these counts proves nonmonotonicity in expectation.

## What survives a longer run?

Follow the same six prefixes. The short one-minute case spans only about one redraw per link. The two extensions (30,720 and 122,880 frames) span about 16 and 64. The 64-minute rows use `--full`.

| Mean redraw | Horizon | T | Q | Qf | Q stops / 6 |
|---|---|---|---|---|---:|
| 1 s | 64 s | .5202, 4.093, 36.8 | .0780, 5.890, 22.9 | .7047, 3.703, 42.3 | 6 |
| 1 s | 16 min | .4845, 4.253, 41.6 | .0052, 50.784, 22.9 | .7074, 3.699, 44.5 | 6 |
| 1 s | 64 min | .4812, 4.241, 41.6 | .0013, 195.085, 22.9 | .7070, 3.697, 44.7 | 6 |
| 1 min | 64 s | .6470, 3.533, 17.3 | .5975, 2.566, 18.9 | .6840, 3.491, 26.2 | 3 |
| 1 min | 16 min | .6649, 3.160, 15.6 | .0913, 4.888, 21.0 | .7285, 3.380, 30.9 | 6 |
| 1 min | 64 min | .6077, 3.523, 16.9 | .0228, 13.103, 21.0 | .6763, 3.625, 33.3 | 6 |

At 16 minutes T beats Q on both metrics on all six seeds at both redraw times. At one second Qf beats T on both on all six, while at one minute the pooled comparison splits. With one common redraw flag and fresh independent bits the 16-minute results are T .4958, 4.147, 40.9 versus Q .0027, 95.837, 20.9 at one second and T .6186, 3.498, 18.1 versus Q .0852, 5.028, 19.5 at one minute (`--full`). Q stops in all six runs at each setting.

At one second, 16 minutes of traffic yield 175,330 offers. T delivers 89,312, loses 84,101 at admission and 1,763 to retries, and retains 154. Q delivers 958, loses 174,090 at admission and none to retries, and retains 282. Delay at the 95th percentile is 124 frames for T and 53 for Q. Q's shorter delay describes only the early survivors. Across the six runs its 46,080 beacons raise its data-only price of 2.684 to 50.784. At 64 minutes the same 958 deliveries carry 184,320 beacons. After a certified stop with positive deliveries, the delivery count is constant and the periodic control count grows without bound. The price then diverges on that continuation. This argument gives no probability or time to a stop.

## Timer and source checks

The [source comparison](../oracles/tree-literature.md) distinguishes pinned TinyOS from the papers. As a sensitivity test use the illustrated two-position beacon window and interpret 32 retransmissions as 33 attempts **on both sides**. Use an inclusive 15-tenths margin at the tree and double from 2 to 115,200 frames (62.5 ms approximates 64 ms, upper bound one hour). Keep the same experimental reset. The table uses the 16-minute independent runs. $P_{\rm obs}$ is total relay turns divided by total beacon transmissions, counting losses. It measures airtime use, not time between successful reports. Reset counts sum over both relays and all six tapes.

| Mean redraw | Tree clock | T | Q | $P_{\rm obs}$ for T | Resets |
|---|---|---|---|---:|---:|
| 1 s | Pinned | .4845, 4.253, 41.6 | .0052, 50.784, 22.9 | 39.9 | 7,534 |
| 1 s | Pinned, reset off | .4980, 4.019, 39.2 | same | 2,378.3 | 0 |
| 1 s | Paper variation | .4727, 4.373, 42.7 | .0052, 50.784, 22.9 | 28.3 | 7,397 |
| 1 min | Pinned | .6649, 3.160, 15.6 | .0913, 4.888, 21.0 | 84.0 | 7,030 |
| 1 min | Pinned, reset off | .6041, 3.243, 15.3 | same | 2,378.3 | 0 |
| 1 min | Paper variation | .7125, 3.030, 15.6 | .0913, 4.888, 21.0 | 64.3 | 7,026 |

Resets lower the pooled tree rate at one second and raise it at one minute here. The tree's timer cap alone predicts neither charge. The paper variation changes several parameters together. These are comparisons of specified policies with FIFO, no null packets and reserved turns. The CTP and BCP field experiments use different traffic, routing and signalling mechanisms.

## Reproduction

From the routing directory run `python scripts/experiments/tree_sweep.py`. Add `--full` for the extended horizons and `--detail` for seed counts, terminal states and paired gaps. Each sign string records rate, price and delay in order. A plus favours the tree, a minus favours the queue, and a question mark marks an undefined ratio. Comparisons use integer cross-products. In the JSON, `TP/QP` is the paper variation, `T0` suppresses resets, and `T5.8` is the periodic tree with $W=5,P=8$. The script rechecks the finite reversals and verifies that extending a certified stop adds no data attempts or deliveries.

## Connected nodes

- Uses [Five checks on a collection tree](../../anchors/tree.md)
- Uses [What CTP, BCP and quickest detection already establish](tree-literature.md)
- Enables [Delivery and radio price switch at different coherence times](../proofs/tree-cross.md)
- Enables [When the queue sender stops learning, and how to keep it transmitting](../proofs/tree-silence.md)
- Enables [Independent checks on local feedback and the crossover](tree-oracle.md)
- Enables [What was checked in the local feedback cycle](tree-audit.md)
- [Research index](../../INDEX.md)
