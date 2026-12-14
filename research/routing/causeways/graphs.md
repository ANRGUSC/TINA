---
id: "causeway-graphs"
title: "How much traffic fits during an outage?"
state: "S8"
track: "causeway"
status: "verified"
branch_budget_remaining: null
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-graph-cases", "proof-distance", "proof-capacity-jump", "proof-geometry", "direct-flow", "proof-fixed", "proof-timing", "proof-residual", "proof-line", "hybrid-paths"]
enables: ["oracle-graph-review"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/GraphCases.lean", "theorems": ["Pressure.GraphCases.tandem_counts", "Pressure.GraphCases.cycle_counts", "Pressure.GraphCases.neck4_counts"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Geometry.lean", "theorems": ["Pressure.warm_optimum"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/FixedOrder.lean", "theorems": ["Pressure.FixedOrder.half", "Pressure.Fork.sharp"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Residual.lean", "theorems": ["Pressure.Input.residual_finite"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Timing.lean", "theorems": ["Pressure.Timing.separation"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/Separation.lean", "theorems": ["Pressure.Line.simultaneous", "Pressure.Line.thirty_two"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "anchors/scripts/graph_anchors.py", "command": "python anchors/scripts/graph_anchors.py", "last_exit_code": 0}, {"path": "scripts/plan.py", "command": "python scripts/plan.py", "last_exit_code": 0}, {"path": "scripts/plan.py", "command": "python scripts/plan.py --reverse", "last_exit_code": 0}, {"path": "scripts/flowplan.py", "command": "python scripts/flowplan.py", "last_exit_code": 0}, {"path": "scripts/experiments/paths.py", "command": "python scripts/experiments/paths.py", "last_exit_code": 0}]}
extension_hooks: []
---

# How much traffic fits during an outage?

How many packets can a network accept while its exits are down,
and how many will reach the sink when they recover? Start with two
queues that hold 11 each. A transmission to the second queue requires
a backlog difference greater than two. Its exit needs more than two
packets. Fill from empty until the first queue is full and all transfers
have stopped. Then restore the exit and stop arrivals.

| Stage | Source | Relay | Total queued | Delivered in this recovery |
|---|---:|---:|---:|---:|
| Saturated | 11 | 9 | 20 | |
| At rest after recovery | 4 | 2 | 6 | 14 |

Why 14 instead of 20? The last six packets maintain the pressure
gradient. With no further arrivals they stay. Another 14 offers can now
be admitted and delivered **in count** every cycle. A batch of 15 loses
one. The IDs reaching the sink can belong to earlier cycles.
The [earlier tandem replay](../scripts/experiments/tandem.py) uses
an ungated final drain and counts all 20 residents as deliveries.
Here the ordinary pressure gates stay active.

Run the [five examples](../anchors/scripts/graph_anchors.py) with
`python3 anchors/scripts/graph_anchors.py` from `research/routing`.
[GraphCases.lean](../lean/Causeway/GraphCases.lean) proves the profiles,
counts and repeatability for this tandem (`tandem_counts`), a diamond,
a directed cycle and two networks differing by one queue slot.

## 1. Why the answer survives arbitrary topology

Use any finite directed graph. Queue $v$ has integer occupancy $0\le q_v\le C_v$.
A successful internal transmission moves one packet from $u$ to $v$
when $q_u>q_v+h$ and $q_v<C_v$, using the current counts. The edge
penalty $h$ is a positive integer. An open exit removes one packet
when its queue exceeds the exit's nonnegative integer threshold.
Moves are serial. They may be chosen in any legal order. A state
is stable when no move is possible under the current exit setting.
Settling means continuing until stable. Each move strictly decreases
the sum of squared queue lengths, so settling terminates.

With exits closed, let $E_i$ be the least stable vector full at source
$i$. With exits open, let $B$ be the greatest stable vector. Compare
vectors separately at each queue. From an internally stable state $x$,
saturating at $i$ gives $\max(x,E_i)$. Complete recovery from an
internally stable state $y$ gives $\min(y,B)$. These extrema exist.
For example, fill from zero and drain from capacity. Each stable upper
bound full at the source is preserved during filling. The endpoint
itself is such a bound, so it must be the least one. Recovery uses
the reverse argument. See [Saturation](../lean/Sea/Saturation.lean)
and [Cycles](../lean/Sea/Cycles.lean).

For one source, prime once from empty by filling to saturation and recovering.
Set $R=\min(E_i,B)$. Offer $n$ packets while exits are closed.
Settle between offers and after the last one, before opening exits.
Refuse only at a full queue. At recovery the network returns to $R$ and delivers

$$\min(n,W),\qquad W=\sum_v\max(0,E_i(v)-B_v).$$

A partial fill can end in different states. They all lie between $R$
and $E_i$, so taking their minimum with $B$ gives the same $R$.
Conservation determines the count. No reset or unconditional flush
is needed.

## 2. Compute the answer from distances

If all capacities are $C$, let $D_i(v)$ be the shortest directed cost
from $i$ to $v$ plus the shortest cost from $v$ to an exit, including
its threshold. A missing walk contributes zero usable space. Then

$$W(C)=\sum_v \max(0,C-D_i(v)).$$

In the tandem each cost is four. Each queue therefore supplies seven
usable slots. Giving **every** queue one extra slot adds exactly the
number of vertices with $D_i(v)\le C$. Walks may revisit vertices. A
side branch that has to send packets back through its parent can store
traffic too. [Distance.lean](../lean/Sea/Distance.lean) proves both
formulas. With unequal capacities use [clipped walks](../lean/Sea/Paths.lean).
An extreme example has one edge to a relay with the only exit, both
thresholds one, source capacity $N\ge3$
and receiver capacity one. It delivers zero. Raising just the receiver
to two yields $N-1$ deliveries per saturated cycle
([proof](../lean/Sea/Avalanche.lean)).

## 3. Multiple sources can compete for the same slot

Now start at $B$ with known demands $d_i$. Each source can potentially
occupy the slots above $B_v$ up to $E_i(v)$ at each vertex.
For a set of sources $S$, count each such slot only once. This gives
its rank $r(S)$, the most admissions possible with unlimited offers from the set. Write $d(S)$ for
the total requests from the set and take an empty maximum as zero.

$$r(S)=\sum_v\max_{i\in S}\max(0,E_i(v)-B_v).$$

**Minimum refusals equal the largest subset deficit.** The corresponding
delivery count over complete recovery is total demand minus this loss.

$$L^*=\max_{S\subseteq V}\max(0,d(S)-r(S)).$$

This optimum allows a controller to choose the next source after
observing each settled state. Every transfer order is allowed. Here is
why the information suffices.

1. To bound a group, take the componentwise maximum $z$ of its peaks
   and $B$. Each accepted offer from that group increases
   $\sum_v\min(q_v,z_v)$ by one. A legal transfer cannot decrease this
   sum because $z$ is stable. Thus any history respects the rank bound.
2. Select requests while all group inequalities hold. Each rejected
   request belongs to a group with no slack. Such tight groups are
   closed under union since shared slots count only once. Their union
   certifies the exact number of rejections.
3. To serve the selection, replace $B$ by the current settled $q$ in
   the rank formula. A group is tight when its remaining selected demand
   equals that rank. Choose a requested source $i$ in a minimal tight
   group of positive demand, or any requested source if there is none.
   The new settled state lies between $q$ and $\max(q,E_i)$. Its total
   rises by one, so it adds exactly one slot marked for $i$.
   Tight groups excluding the choice cannot lose that slot.
   By inclusion-exclusion two tight groups have a tight
   intersection and their shared slots are exactly those marked by the
   intersection. By minimality, intersecting with a tight group that
   excludes the choice leaves zero demand and hence no slots.
   Other groups have slack or one fewer request.
   Recompute and repeat. Finally the rejected requests find full queues.

[Admission.lean](../lean/Sea/Admission.lean) proves the adaptive step,
[Deficit.lean](../lean/Sea/Deficit.lean) proves sharpness, and
[Geometry.lean](../lean/Sea/Geometry.lean) joins admission to recovery
in `warm_optimum`. Run the [small planner](../scripts/plan.py) with
`python3 scripts/plan.py` and then add `--reverse`.
The warm triangle admits two per source in both runs with different
source orders. The [cold triangle](../scripts/experiments/multisource.py)
starts empty with three requests per source. None of its 1,680 fixed
orders guarantees all nine admissions. Adaptive selection does.
The overloaded example has six usable slots but four requests at a
source that can reach only three. Exactly one request is refused.

For larger graphs, [flowplan.py](../scripts/flowplan.py) groups slots
marked by the same sources and computes a maximum flow. A minimum cut
certifies the overloaded group without enumerating all subsets. Run
`python3 scripts/flowplan.py` for 50 sources with 100 offers and 100
reachable slots. It delivers only 75 because one group of 25 sources
needs 75 slots and reaches only 50. The implementation is tested in
Python. Lean verifies the underlying admission rule and optimum.

## 4. When the source order is fixed

Compare from the same valid internally stable state, with exits closed.
Admit whenever there is room and settle after each acceptance.
**Every given order admits at least half the optimum.** Let $A$ be
the number accepted. Every refused source is still full at the end
because settled queue counts never decrease during loading. The
rank of that group is at most $A$. Any competitor accepts at most
$A$ from it and at most $A$ from everyone else.
[FixedOrder.lean](../lean/Sea/FixedOrder.lean) proves this and sharpness.

Take a fork from A to B and C with capacities $(2,1,1)$, unit edges
and exit thresholds $(1,0,0)$. Start at the base $(1,0,0)$. Offer A then B. If the first move fills
B, its own request is refused. B then A always fits both. The guarantee
concerns an arbitrary given order. It leaves open how well the best
order chosen in advance can do.

**Why settling matters.** Let one center hold two packets and point
to $m$ empty single-slot leaves, with unit edges. The starting center
count and its exit threshold are both one. All leaf thresholds are
zero. Present $m+1$ requests to the center. With no service between
offers only one fits. With full settling every request fits. In both
cases recovery returns to the same base ([Timing.lean](../lean/Sea/Timing.lean)).

A correction survives arbitrary offer timing. Stop arrivals and settle
internally with exits still closed. Compute $r$ as the largest number
of previously rejected requests
that would fit if each could be retried once in adaptive order. Then
$\mathrm{OPT}\le 2A+r$ by
[`Input.residual_finite`](../lean/Sea/Residual.lean). This is a
diagnostic on the observed endpoint. It does not require the original
system to retry discarded packets.

## 5. Attempts require a separate comparison

On a line with $L\ge2$ queues of capacity $2L$ and unit penalties,
use $L^2$ blackout frames followed by as many recovery frames. Offer
once per blackout frame, visit each internal edge in forward order,
then probe the failed exit if eligible. In recovery try the live exit
and sweep backward. Every actual attempt costs one. Pressure begins
at $(L,L-1,\ldots,1)$ and eager starts empty, their repeating occupancies.
Eager tries whenever the sender is nonempty and relinquishes a packet
on acknowledgment even if the receiver is full. A failed exit attempt
retains the packet under both rules.

| At 32 queues | Delivered | Dropped | Attempts | Attempts per delivery |
|---|---:|---:|---:|---:|
| Pressure | 1,024 | 0 | 33,792 | 33 |
| Eager | 64 | 960 | 32,832 | 513 |

Pressure delivers $L^2$ at $L+1$ attempts per delivery. Eager delivers
$2L$ at $L^2/2+1$. Both ratios can grow without bound in favor of pressure
([`simultaneous`](../lean/Causeway/Separation.lean)). Pressure uses
more raw attempts here. At 32 queues, FIFO releases 528 prior residents
and 496 requests from the present cycle. In the [FIFO replay](../scripts/experiments/paths.py)
giving eager a free check for receiver space makes both metrics tie
at every tested length from 2 through 32. Limiting recovery to $2L$
frames also erases the delivery advantage in the repeated short runs.

These results isolate mechanisms in an idealized pressure rule.
They require neither a stochastic channel law nor a shortest-path
routing implementation. They do not model the full BCP or CTP stacks,
supply a deadline guarantee, or establish a universal volatility threshold.
A field test should vary how many offers precede useful
feedback or usable service, with losses classified by where they occur.

## Reproduce

Use Python 3.12 and Lean 4.19.0 from `research/routing`.
Run the [full check](../scripts/verify.py) with `python3 scripts/verify.py --clean`. For the proof checks alone,
run `lake build` and `lake env lean -DwarningAsError=true Audit/All.lean`
from `lean`.

## Connected nodes

- Uses [Five explicit graph instances verified in Lean](../nodes/proofs/graph-cases.md)
- Uses [Exactly how much burst traffic can a graph absorb?](../nodes/proofs/distance.md)
- Uses [One receiver slot can unlock arbitrarily many deliveries](../nodes/proofs/bottleneck.md)
- Uses [From distances to exact multi-source deliveries](../nodes/proofs/geometry.md)
- Uses [Compute the optimum without enumerating source subsets](../nodes/direct/flow.md)
- Uses [Every prescribed order gets at least half the adaptive optimum](../nodes/proofs/fixed-order.md)
- Uses [Deferring transfers can cost an unbounded factor](../nodes/proofs/timing.md)
- Uses [Measure the cost of refusing before queues settle](../nodes/proofs/residual.md)
- Uses [An unbounded gap on a single path](../nodes/proofs/line.md)
- Uses [Which assumptions make the single-path gap disappear?](../nodes/hybrid/path-checks.md)
- Enables [Independent build and reading of the graph results](../nodes/oracles/graph-audit.md)
- [Research index](../INDEX.md)
