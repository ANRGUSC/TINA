---
id: "oracle-distance"
title: "Independent distance and capacity checks"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-distance", "proof-capacity-jump"]
enables: []
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/distance.py", "command": "python scripts/experiments/distance.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent distance and capacity checks

Run [distance.py](../../scripts/experiments/distance.py) for a JSON summary.
The simulator starts empty, offers one unit when the source has room, and
scans the edges in order. Each successful hop changes both queues immediately.
Once the source is full and no hop is legal, offers stop and exits open.
The simulator counts actual departures until quiescence. It uses one serial
order per case, with a reverse-order replay on the large tree.

## Uniform capacities

A separate Dijkstra search runs forward from the source and backward from
the exits, seeded with their thresholds. Write D(v) for the sum of those
two distances. The checks compare each observed occupancy decrease with
max(0, C − D(v)), taking unreachable terms as zero. They compare the measured
change in departures W(C+1) − W(C) with the number of vertices with D(v) ≤ C.

On three vertices each directed link between distinct vertices is absent or
has gap 1 or 2. Each exit is absent or has threshold 0 or 1. Across all 19,683
networks and C from 0 to 6, the checks pass for 137,781 replays and 118,098
marginals. Equality D(v) = C occurs in 36,945 marginal checks. Additional
cases include a weighted cyclic graph with parallel links, multiple exits,
a self-loop and disconnected vertices.

### Why a walk may need to revisit a vertex

Take 0 → 1 → 2 with an extra 1 ↔ 3 branch. Internal gaps are one and
vertex 2 has exit threshold zero. At C = 5 the peak (5,4,3,3) falls to
(2,1,0,2), releasing ten units. Vertex 3 contributes one through the walk
0 → 1 → 3 → 1 → 2. Restricting to simple paths gives nine.

A bidirected binary tree of depth eight has 511 vertices. Add one edge from
its root, the source, to a new queue with exit threshold zero. All edges
have gap one. Each tree vertex at depth d has D = 2d + 1. Replay gives
W = 1,020, 1,532 and 2,044 at capacities 17, 18 and 19. Enumerating only
simple paths gives 34 at capacity 18.

## Heterogeneous capacities

Two grids compare each vertex's occupancy decrease before and after a single
improvement. The two-vertex grid uses capacities 0–5, gaps 1–4 and exit
thresholds 0–4. The three-vertex grid uses capacities 0–4, gap one and exit
threshold zero. Every edge and exit may also be absent. Across 96,400
replays, none of 683,520 comparisons decreases any vertex's contribution.
Changes include adding capacity, links or exits and lowering penalties.
These are finite checks.

For 0 → 1 with gap and exit threshold one, capacities (N,1) release nothing.
At (N,2), the peak (N,2) falls to (2,1), releasing N − 1. The program checks
N = 3 through 128, 1,024 and 65,536. At N = 10, raising the second capacity
from zero through three gives successive gains of 0, 9 and 1. Thus single-queue
gains need neither increase nor decrease. Substituting each queue's own
capacity into the uniform formula predicts eight at both (10,1) and (10,2).
The actual values zero and nine rule out both directions of a bound.

## Connected nodes

- Uses [Exactly how much burst traffic can a graph absorb?](../proofs/distance.md)
- Uses [One receiver slot can unlock arbitrarily many deliveries](../proofs/bottleneck.md)
- [Research index](../../INDEX.md)
