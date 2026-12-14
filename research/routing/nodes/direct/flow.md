---
id: "direct-flow"
title: "Compute the optimum without enumerating source subsets"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["direct-plan", "proof-bipartite", "proof-admission"]
enables: ["causeway-graphs"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/flowplan.py", "command": "python scripts/flowplan.py --self-check", "last_exit_code": 0}, {"path": "scripts/flowplan.py", "command": "python scripts/flowplan.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Compute the optimum without enumerating source subsets

Run these commands from `research/routing`. Keep [flowplan.py](../../scripts/flowplan.py) and [plan.py](../../scripts/plan.py) together. Both scripts use only the Python standard library. Python 3.10 or later is sufficient.

```sh
python3 scripts/flowplan.py
python3 scripts/flowplan.py --self-check
python3 scripts/flowplan.py graph.json
python3 scripts/flowplan.py --reverse graph.json
python3 scripts/flowplan.py --allocate-only graph.json
```

With no file the script runs a 50-source example. Use `-` for standard input. The following input delivers nine packets. Reducing the second capacity to one blocks the receiver at rest and reduces deliveries to zero.

```json
{"capacities":[10,2],"edges":[[0,1,1]],"exits":[[1,1]],"demand":[9,0]}
```

Vertices are numbered from zero. Capacities and demands are equal-length, nonempty lists of nonnegative integers. An edge `[u,v,h]` with integer penalty $h\ge 1$ moves one packet when $q_u>q_v+h$ and $v$ has space. An exit `[v,h]` with $h\ge 0$ sends one packet out when open and $q_v>h$. Offers may be reordered. All transfers are reliable, serial and checked against current occupancies.

## Using the planner

- `allocate(spec)` or `--allocate-only` returns the warm occupancy, a maximum batch in `selected`, and its certificate in `bounds`. This mode handles large packet counts without simulating individual moves.
- `plan(spec, reverse=False)` closes exits, admits the selected batch with a full relaxation after every offer, checks one refusal at each oversubscribed source, then opens exits and settles again. Repeated identical refusals are counted together. `--reverse` reverses the scan order of legal moves. `admission_order` records the first 256 accepted offers and `order_omitted` counts the remaining ones.
- `Policy(spec)` supports an external scheduler. Start at a copy of `policy.initial` with exits closed. Ask `policy.next_source()` for the next vertex. Offer one packet there, complete any legal internal relaxation, and call `policy.observe(q)` with the new occupancies. Repeat until the choice is `None`. Then process refusals and open the exits. The observer checks stability, capacity, the one-cell change and its coverage. The caller is responsible for using legal transitions between observations.
- `bounds.witness` lists a subset, its demand, its rank and their difference. That difference equals `minimum_loss`. The empty subset certifies zero loss. `singleton_ranks` follows `active_sources` order. Maximum batches can differ between planners or between tie-breaking rules.
- CLI output is JSON. Invalid input gives exit status 2. A failed internal consistency check gives status 1.

**The default example** has 50 sources with one local place each and 50 shared receiver places. Sources 0 through 24 request 75 offers but can use only 25 local and 25 shared places. The other 25 sources request just 25 offers. Total demand and total reachable space both equal 100. The subset deficit is 25. Both transfer orders deliver 75, using a flow network with 52 slot groups and 125 source-to-group arcs.

## Why the flow certifies the optimum

At a stable occupancy $q$, let $E_i$ be the least internally stable profile full at source $i$. Each source covers the still-empty cells

$$
A_i(q)=\{(v,k):q_v<k\le E_i(v)\}.
$$

The storage rank of a subset $S$ is $r_q(S)=|\bigcup_{i\in S}A_i(q)|$. This follows by taking the coordinatewise maximum of $q$ and the source profiles. The admission inequalities require the accepted count of every subset to be at most this rank.

At each vertex, sort the distinct profile heights above $q_v$. Between successive heights the same set of sources covers every cell. Merge intervals with the same source set, even across vertices. A group of width $c$ contributes capacity $c$ to the flow sink.

The flow root supplies each source $i$ up to demand $d_i$. Each source has an arc to every group it covers, of capacity $D+1$ where $D=\sum_i d_i$. Cutting all root arcs costs only $D$, so a minimum cut cannot cross a source-to-group arc. For source-side set $S$ its least possible cost is

$$
D-d(S)+r_q(S).
$$

Integral maximum flow therefore selects exactly $D-\max_S (d(S)-r_q(S))$ offers. The residual vertices reachable from the root give the reported minimizing cut. Flow into the groups certifies the subset inequalities for the selected counts. The adaptive construction below realizes those counts under the pressure dynamics.

## Why the next choice is safe

Consider a flow serving the current remaining batch exactly. Ignore the root and stop at the sink. In the residual graph every source can reach every group it covers. A group can return to any source supplying positive flow to it. A group with spare capacity also reaches the sink.

A tight subset has remaining demand equal to its rank. Its groups must be full and supplied entirely from that subset. Thus paths from the subset stay inside its sources and groups. Conversely, if a positive source cannot reach the sink, its reachable sources form a tight subset. All their groups are full and all suppliers of those groups are reachable.

The policy marks all predecessors of the sink by reverse search. If every positive source is marked, no positive tight subset exists and any positive source is safe. Otherwise, scan the remaining positive sources and start a reverse search at each unmarked one. Choose the **last new root**. Every positive source reachable from that root can reach it back. A source marked earlier would already have marked the root, and the final reverse search marks every remaining positive source.

Suppose a tight subset excluding the choice covered one of its groups. The group would be full and have a positive supplier in the subset. The choice could reach that supplier, which could reach the choice back. This contradicts closure of the tight subset. Thus no group available to the choice overlaps any tight subset excluding it.

The choice has room. Its positive remaining demand requires positive singleton rank. If its queue were full, stability would imply $E_i\le q$ and that rank would be zero.

A single accepted offer followed by legal relaxation adds precisely one cell in the chosen profile. Stability bounds the new state between $q$ and $q\vee E_i$, and mass rises by one. Sets containing the choice lose one unit of demand as well as one unit of rank. Tight sets excluding it lose nothing. All other sets have at least one unit of slack. The policy removes the observed cell from its group and recomputes a flow for the remaining demands. This argument covers every legal relaxation order.

At the end, any outstanding demand must meet a full source. Admitting even one more offer would contradict the minimum cut.

The warm start is the greatest live-stable profile. Closed admission from this profile leaves a stable state above it. Live recovery returns to the starting profile by the stable lower bound and greatest-profile property. Conservation gives one delivery per accepted offer over the cycle. Occupancies do not identify individual packets.

## Cost and checks

With $n$ vertices and $m$ positive-demand sources there are at most $nm$ nonempty groups and at most $m$ bridges per group. Source sets are stored as bit masks. No subset table or per-packet expansion is needed to compute the optimum. For a flow graph with $N$ vertices and $M$ arcs, iterative Dinic flow takes $O(N^2 M)$ worst-case arithmetic operations and $O(N+M)$ graph storage. The reverse searches together cost $O(N+M)$. Large bit masks and capacities also affect integer-operation costs.

Replay solves a fresh flow for each nonempty remainder and simulates every accepted packet and legal transfer. For very large counts use allocation only. The guarantee assumes a warm start, reorderable offers, full internal relaxation between offers, and complete recovery. It does not optimize a prescribed arrival order, packet identities or transmission cost.

The deterministic self-check uses seed 1729. It compares 206 small graphs against the subset planner in both scan orders, then checks 819 adaptive decisions against every tight subset during shuffled replays. It also tests both orders on the 50-source graph and a single group of capacity $10^{18}$. Only the small-instance test oracle enumerates subsets.

The [admission theorem](../proofs/admission.md) and
[sharp optimum](../proofs/geometry.md) are machine checked.
The reduction, implementation and differential tests on this page
are separate algorithmic evidence. Lean does not verify the Python code.

## Connected nodes

- Uses [Plan a burst on your own graph](plan.md)
- Uses [Every finite bipartite neighborhood constraint occurs at capacity two](../proofs/hall.md)
- Uses [Exact admission against arbitrary legal transfer choices](../proofs/admission.md)
- Enables [How much traffic fits during an outage?](../../causeways/graphs.md)
- [Research index](../../INDEX.md)
