# How much traffic can backpressure save during an outage?

A finite network can have **100 usable queue slots and still lose 25 of
100 offers**. In the [50-source example](nodes/direct/flow.md), 25 sources
offer 75 packets but can reach only 50 slots. The remaining space is
somewhere else. No legal schedule can admit more than 75. A controller
that chooses the next source after each round of transfers attains 75
even if an adversary chooses the transfers.

[Read the graph proofs](causeways/graphs.md) · [Try your graph](nodes/direct/flow.md) · [Earlier comparisons](causeways/routing.md) · [All results](INDEX.md) · [Open questions](FRONTIER.md)

## An exact answer on finite directed graphs

The pressure rule moves one packet from $u$ to $v$ if $v$ has space
and $q_u>q_v+h_{uv}$ for a positive integer edge penalty. During an
outage the sink exits are closed. During recovery an exit can send if
the queue exceeds its threshold. Successful moves occur one at a time
using current occupancies. Settling means continuing until no move is
legal. It leaves a gradient of packets in the network.

Let $B$ be the greatest settled occupancy with exits open. Start there.
Suppose each source $i$ offers $d_i$ packets during the outage and
all queues have capacity $C$. For each vertex $v$, compute $D_i(v)$,
the cheapest walk from $i$ through $v$ to an exit, including the exit
threshold. With $(x)^+=\max(0,x)$, missing walks worth zero and empty
groups contributing zero, define

$$r(S)=\sum_v\max_{i\in S}(C-D_i(v))^+.$$

This counts usable slots reachable by a group of sources, counting
each shared slot once. Demand $d(S)$ is the sum over that group.
The [exact minimum loss](nodes/proofs/geometry.md) is

$$L^*=\max_{S\subseteq V}(d(S)-r(S))^+.$$

The lower bound holds for every history of closed-exit admissions.
To attain it, the controller may reorder a known batch and observe
settled occupancies before choosing each next source. Complete recovery
returns to $B$ and delivers total demand minus $L^*$, in count.
[Unequal capacities](nodes/proofs/walks.md) use clipped profiles in
place of ordinary distances. [Finite priority classes](nodes/proofs/priority.md)
can attain maximum count and maximum admitted value together.

## What changes when arrivals cannot be reordered?

* **Prescribed order.** Accept when there is space and settle after each
  acceptance. [Any order gets at least half](nodes/proofs/fixed-order.md)
  the adaptive optimum. A three-queue fork attains half. On a triangle
  [none of 1,680 fixed orders](nodes/friction/fixed.md) guarantees all nine
  requests, while adaptive order does.
* **Fast arrivals.** Without time for transfers, [one source can admit one
  instead of arbitrarily many](nodes/proofs/timing.md). If $A$ requests
  were accepted and $r$ is the maximum number of rejected requests that
  fit on one retry each in adaptive order after settling, [the optimum is at most $2A+r$](nodes/proofs/residual.md).
* **Intermittent service.** From $B$, [arbitrary pauses and temporary
  restrictions](nodes/proofs/interruptions.md) preserve the return to $B$
  and the count of accepted arrivals over complete recovery, even when
  the queues never settle during the interruption.
* **Network design.** One extra slot at a single relay can [unlock
  arbitrarily many deliveries](nodes/proofs/bottleneck.md). A side branch
  that rejoins its parent can count as storage. On a [512-queue example](nodes/oracles/geometry.md)
  the walk formula gives 1,532 releases where counting only simple paths
  would give 34.

## Does pressure also cost fewer transmissions?

Sometimes. This question needs a comparator and an attempt schedule.

| Warm period on a 32-queue line | Delivered | Tail losses | Attempts | Attempts per delivery |
|---|---:|---:|---:|---:|
| Pressure | 1,024 | 0 | 33,792 | 33 |
| Eager, ACK before capacity check | 64 | 960 | 32,832 | 513 |
| Eager, free receiver-space check, FIFO replay | 1,024 | 0 | 33,792 | 33 |

The [single-path proof](nodes/proofs/line.md) gives unbounded ratios
in both metrics for the first two rows as the line, queues and burst
grow together. It charges pressure for all failed exit probes.
The [controls](nodes/hybrid/path-checks.md) show how much depends on
receiver feedback and the recovery duration. Pressure spends 960 more
raw attempts in this example. Equal delivery counts need not mean equal delays.

For a **separate delayed-routing model**, [arbitrarily correlated relay
outages](nodes/proofs/many-relays.md) give two sharp thresholds. Let $m$
be the number of choices committed before useful feedback. Assume every
relay has positive blockage risk, some relay always works, blocked
nonempty relays retry and all residents drain reliably at the end.
A comparator told a working relay after its first least-risk assignment
strictly wins on pooled attempts per delivery once $m$ exceeds the
largest capacity among least-risk relays. To strictly win on **both**
metrics against every delayed policy, $m$ must exceed the sum of all
capacities. Both conditions are necessary and sufficient under the
specified observations.

These are idealized models. The results isolate queue occupancy,
timing and information. They establish no universal volatility threshold
for deployed BCP versus CTP. The [field hypothesis](nodes/friction/attribution.md)
and [earlier packet simulator](nodes/hybrid/network.md) describe that gap.

## Run the calculations

From `research/routing` use Python 3.12. Only the standard library is
needed for the planners. The [flow implementation](scripts/flowplan.py)
computes the optimum and a minimum-cut witness, then chooses the next
source after every observed relaxation. Use `--allocate-only` to skip
packet-by-packet replay. [Input format and algorithm](nodes/direct/flow.md).

```sh
python3 scripts/flowplan.py
python3 scripts/flowplan.py --self-check
echo '{"capacities":[10,2],"edges":[[0,1,1]],"exits":[[1,1]],"demand":[9,0]}' | python3 scripts/flowplan.py -
```

The last command delivers nine. Change the second capacity to one
and the receiver stays full at the recovery threshold. All nine are
refused at the source. The [subset planner](scripts/plan.py) is an
independent selection method for up to 12 active sources.

## Verification

Run `python3 scripts/verify.py --clean` here with Lean 4.19.0 available
via Lake or Elan. The [driver](scripts/verify.py) builds the Lean Std
project, [audits 583 public declarations](lean/Audit/All.lean),
rejects proof placeholders and unexpected axioms, runs 16 replay commands
and validates the [research graph](INDEX.md). See the
[verification record](.rising-sea/verification.json) and [independent review](nodes/oracles/graph-audit.md). The Lean results
concern mathematical transitions. The Python programs are separately tested.

For just the proofs, run the following.

```sh
cd lean
lake build
lake env lean -DwarningAsError=true Audit/All.lean
```

## Earlier results and relation to TINA

The [first cycle](cycle-one.md) covers source withholding, delays,
two relays, Markov interference, the 1,728-run comparison and its
relation to TINA and the published protocols. Its tandem comparison
delivers all 20 residents with an ungated final drain. The new
[gated recovery](nodes/proofs/cycles.md) delivers 14 and retains six.

Explore the [two-run characterization of arbitrary saturation and
recovery programs](nodes/proofs/programs.md), the [capacity-two
construction for Hall's inequalities](nodes/proofs/hall.md) and
[packet accounting for cycles and detours](nodes/proofs/ledger.md).
The [reusable results](HOOKS.md) and [next experiments](FRONTIER.md)
identify what remains open. TINA's existing manuscripts, archives
and Lean projects keep their original toolchains.
