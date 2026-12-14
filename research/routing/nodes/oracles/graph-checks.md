---
id: "oracle-graphs"
title: "Independent enumeration of directed graphs and outage sets"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["anchor-graphs", "sea-pressure", "proof-feedback"]
enables: ["refuted-early", "proof-many", "proof-programs"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/graph_oracle.py", "command": "python scripts/experiments/graph_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent enumeration of directed graphs and outage sets

Run the [independent checker](../../scripts/experiments/graph_oracle.py) to emit the full results as JSON. The program uses only the Python standard library. Counts are deterministic.
These searches can falsify a general claim. Their finite coverage alone cannot establish one.

## Graphs

For one, two and three vertices the respective capacity ranges are 0–7, 0–5 and
0–3, with capacities in sorted order to remove relabelings. For each ordered pair
of distinct vertices with positive receiver capacity, try absence and every
integer gap from 1 through sender capacity minus one. Larger gaps, self-loops
and zero-capacity receivers cannot enable a move. Parallel links reduce to the
smallest gap for reachability. Order counts refer to these reduced graphs.
Three selected larger graphs include a diamond and directed cycles.

Every legal unit transfer requires free space and strictly exceeds the gap.
Fill allows an accepted offer whenever the source has room. It ends only at
a full source with no legal hop. Recovery enables each possible choice of
exit thresholds, including no exits. The search processes successors before
predecessors using increasing squared occupancy for hops and exits, and
decreasing mass first for fill. It propagates both schedule counts and any
endpoint disagreement. Each empty schedule counts once.

Over 1,594 graphs with 48,332 internally stable starts, direct enumeration of
the stable vectors gives the least one with the selected source full, E,
and the greatest one respecting all exits, B. From each stable x the computed
fill ends at max(x,E) and recovery at min(x,B), coordinate by coordinate.

| Phase | Start and parameter cases | Maximal orders |
|---|---:|---:|
| Fill | 142,650 | 214,529 |
| Recovery | 2,607,745 | 196,115,843 |

For each graph the checker closes the observed source fills and single-exit
recoveries under composition, starting with identity. It verifies that every
observed multi-exit map belongs to the closure. This covers every finite
motif length on the tested graphs. All 205,185 maps, counted separately
per graph, satisfy F(F(x)) = F(x) across 7,395,348 map inputs.

## Where the conclusions fail

The JSON includes executable witnesses. Vertex numbers start at zero.
All internal gaps below are one unless stated otherwise.

- On the fork 0 → 1 and 0 → 2 with capacities (2,1,1), two offers can settle
  at (1,1,0) or (1,0,1). Opening only exit 1 at gap zero releases one or zero.
- On that full fork, opening both leaf exits at zero gives serial rest
  (1,0,0). Simultaneous rounds give (2,0,0), (0,1,1), then (0,0,0).
- On 0 → 1 with capacities (2,2), reporting the old receiver value zero at
  (2,1) permits a spurious hop. Refilling reaches (2,2).
- With capacities (3,3,2), fill at 0 on 1 → 0 → 2 and recover on
  2 → 0 → 1 with exit 2 at gap one. From empty, successive rests are
  (2,1,1), (2,2,1), (3,2,1) for every order. The graph switch enables a
  new hop at recovery entry. Across the search, 886,420 unstable start
  and exit combinations have multiple recovery endpoints.
- A two-way zero-gap link cycles a single unit forever. Premature rejection
  and dropping at a full receiver also break admission accounting.

## Blind assignments

Each positive-capacity relay starts empty. After each assignment, every
working relay serves one resident if present. The outage subset stays fixed
for the burst. For assignment counts x and blocked subset S, the simulated
loss equals the sum of (xᵢ − Kᵢ)⁺ over S. Thus expected loss is the dot
product of this excess vector with marginal outage probabilities p. Its
minimum is minᵢ pᵢ times (m − Σᵢ Kᵢ)⁺. Total excess is at least that
positive part, and any chosen cheapest relay can take all unavoidable excess.
The checker verifies those support conditions for every tested capacity and
length. They apply to arbitrary real marginals on that domain.

All blind words of length 0–7 are simulated in each outage world. For one
to three relays, capacities independently range over 1 and 2 and all joint
laws with denominator four are tested. For four relays use (1,1,1,2) with
denominator three. The 563,552 word-world runs give 591,200 weighted
count-vector objectives and 28,848 exact minima. Equal marginals give
identical blind objectives. The final witnesses show how queue feedback
or time-varying outages can change the loss at fixed marginals.

## Connected nodes

- Uses [Five finite queue graphs](../../anchors/graphs.md)
- Uses [Legal transfers and equilibrium bounds](../sea/pressure.md)
- Uses [Sharp delay thresholds with arbitrary later feedback](../proofs/feedback.md)
- Enables [Arbitrary partial bursts and changing graphs always settle uniquely](early.md)
- Enables [Two exact delay thresholds with arbitrary correlated outages](../proofs/many-relays.md)
- Enables [Two runs determine every stable starting state](../proofs/programs.md)
- [Research index](../../INDEX.md)
