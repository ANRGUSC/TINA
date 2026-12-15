---
id: "anchor-tree"
title: "Five checks on a collection tree"
state: "S0"
track: "anchor"
status: "verified"
branch_budget_remaining: null
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["sea-tree-model", "anchor-five"]
enables: ["proof-tree-detect", "proof-tree-lag", "oracle-tree-sweep", "proof-tree-cross", "proof-tree-silence", "proof-tree-depth", "oracle-tree-oracle", "causeway-tree"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/TreeAnchors.lean", "theorems": ["Routing.TreeAnchors.legacy", "Routing.TreeAnchors.retained", "Routing.TreeAnchors.slow", "Routing.TreeAnchors.fast", "Routing.TreeAnchors.late", "Routing.TreeAnchors.reports"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/tree_sim.py", "command": "python scripts/experiments/tree_sim.py", "last_exit_code": 0}, {"path": "anchors/scripts/tree_anchors.py", "command": "python anchors/scripts/tree_anchors.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Five checks on a collection tree

From the routing directory run `python scripts/experiments/tree_sim.py` for the boundary checks and `python anchors/scripts/tree_anchors.py` for these [five examples](scripts/tree_anchors.py). Each follows the [local radio model](../nodes/sea/tree-model.md). The [simulator](../scripts/experiments/tree_sim.py) reports the stock left at the horizon. Both senders hear acknowledgements only for their own data attempts. A relay broadcasts its cost to the tree or its backlog to the local queue sender.

## 1. Six failures against one

For the [original trace](../nodes/hybrid/estimator.md), let both receivers be sinks. Set `direct=True, K=3, initial=(10,12), W=1, mode="legacy", inclusive=True`. Offer one packet per frame for seven frames. A fails and B succeeds on every attempt. The tree sees $10,14,17,20,23,25,27$ on A. It fails six times, loses four packets at admission and delivers one. The queue waits twice, fails once, loses one packet and delivers four. Each has two left. Adding the old two successful drain attempts explicitly gives prices $9/3$ and $7/6$.

## 2. What a window of failures retains

Keep the two sinks and offer only one packet at frame zero. Use the tree defaults, including a strict margin of 15, initial estimates of 10 and $W=5$. The fifth through eighth failures raise the retained estimate to $14,18,23,28$. Attempt nine succeeds on B. With `mode="fixed"` the estimate stays at 14 through attempt nine, so the packet is still at the source.

## 3 and 4. Two clocks, opposite winners

Use 2,048 frames per seed, seeds 1 through 12, and independent redraws. Set `p=((.85,.98),(.85,.98),(.02,.98),(.02,.98))` in SA, SB, AD, BD order. Set `load=.95, fresh=.5` and use the reciprocal entrance probabilities for independent reverse draws. Both policies use `seed=seed, tie=seed%2, lo=8, hi=8, jitter=False, reset=0` and all other simulator defaults. In particular $K=16,R=30,W=5,V=2$ and control takes one frame to arrive. Only the redraw probability changes.

Each row pools 24,576 frames, 23,393 offers and 6,144 charged control turns. Rate counts deliveries per frame. Price counts all transmissions per delivery. Delay includes both endpoint frames for delivered packets only. The last column gives the mean and the 95th percentile.

| Redraw | Sender | Delivered | Tail drops | Cap drops | Stock | Attempts | Rate | Price | Delay |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1/8 | Tree | 11,890 | 11,068 | 82 | 353 | 55,617 | 0.4838 | 4.6776 | 45.45 / 89 |
| 1/8 | Local queue | 1,012 | 21,828 | 0 | 553 | 9,650 | 0.0412 | 9.5356 | 27.94 / 58 |
| 1 | Tree | 11,039 | 11,993 | 0 | 361 | 52,846 | 0.4492 | 4.7872 | 48.30 / 63 |
| 1 | Local queue | 20,456 | 2,514 | 0 | 423 | 70,211 | 0.8324 | 3.4323 | 40.62 / 58 |

These examples were selected for opposite rankings. The same sender wins on both rate and price in all twelve paired runs at each setting. They do not identify a crossover point.

At $r=1/8$ every local queue run stops sending data by frame 381, numbered from zero. At the horizon each relay has at least 14 packets, with $10Q_i\le2e_{iD}$. Every cached and in-flight backlog report is at least 14. Even with perfect entrance estimates the source has $10(16-14)-2(10)=0$ at best. Neither relay can update its exit estimate while waiting, and later messages repeat the same backlogs. These inequalities persist under every continuation. The script checks this condition on all twelve final states. Short delay among the surviving packets hides the ensuing silence.

## 5. A late cost after a retry drop

Use `K=16, R=2, W=1, gain=10, mode="fixed", delay=2`. Offer packets in frames 0 and 4. Only AD fails. A spends turns 0 and 2 on beacons, losing the first. It fails on turns 1 and 3 and discards packet one. The second beacon carries cost 50 and reaches S in frame 4. S switches to B, which delivers the second packet that frame. Five data transmissions and two beacons give a price of seven.

**Formal scope.** [TreeAnchors](../lean/Causeway/TreeAnchors.lean) checks the two estimator traces, both price and delivery comparisons on the given counts, and the last margin and attempt arithmetic. Random draws, radio scheduling, delays and packet counts themselves come from the two Python runs.

## Connected nodes

- Uses [The local radio and the two forwarding rules](../nodes/sea/tree-model.md)
- Uses [Five paired traces](ANCHORS.md)
- Enables [How many failures before the first switch?](../nodes/proofs/tree-detect.md)
- Enables [What one noisy acknowledgement buys between two report ages](../nodes/proofs/tree-lag.md)
- Enables [When the queue stops sampling its own route](../nodes/oracles/tree-sweep.md)
- Enables [Delivery and radio price switch at different coherence times](../nodes/proofs/tree-cross.md)
- Enables [When the queue sender stops learning, and how to keep it transmitting](../nodes/proofs/tree-silence.md)
- Enables [How long a route change takes to reach a fork](../nodes/proofs/tree-depth.md)
- Enables [Independent checks on local feedback and the crossover](../nodes/oracles/tree-oracle.md)
- Enables [What does a failed attempt teach the next sender?](../causeways/tree.md)
- [Research index](../INDEX.md)
