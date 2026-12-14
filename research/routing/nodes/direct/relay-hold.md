---
id: "direct-relay-hold"
title: "A change in the ranking on three relay paths"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-probe", "proof-disruption", "sea-decisions"]
enables: ["proof-persistence", "proof-polynomial", "anchor-rate"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/relay_hold.py", "command": "python scripts/experiments/relay_hold.py", "last_exit_code": 0}]}
extension_hooks: []
---

# A change in the ranking on three relay paths

A controller gets reports about all three relay exits, aged one, two and
three epochs. It chooses the best path it can install for the next three
slots, accounting for its future choices too. Can a sender watching just
the current queues beat it?

**Yes, when exit states redraw independently between epochs.** One simple
per-slot rule loses $19/16$ packets and spends $887/308$ attempts per delivery.
The controller's separate optima are $9/4$ and $13/4$. **The ordering
reverses with persistent interference.** At persistence $31/32$, a single
held policy loses fewer packets and spends fewer attempts per delivery
than the separate minima over *all* causal per-slot rules observing only
queues.

## What changes the ranking?

Each entry gives mean drops out of six offers, then pooled attempts per
delivery. The optimized columns minimize drops, using fewer attempts to
break ties. Values are rounded to four places.

| Persistence | Held, mixed ages | Per-slot differential | Same rule held | Held, fresh exits |
|---:|---:|---:|---:|---:|
| 0 | 2.2500 / 3.4000 | 1.1875 / 2.8799 | 2.2500 / 3.4000 | 1.0781 / 2.0486 |
| 1/2 | 1.7932 / 2.7409 | 0.9531 / 2.8003 | 1.9688 / 3.2171 | 0.8359 / 2.0504 |
| 15/16 | 0.7670 / 2.1472 | 0.7480 / 2.7365 | 1.7227 / 3.0767 | 0.6240 / 2.0518 |
| 31/32 | 0.6813 / 2.1053 | 0.7334 / 2.7322 | 1.7051 / 3.0673 | 0.6089 / 2.0519 |

The per-slot rule responds to a failed exit while the mask is still
unchanged. Holding that same rule for three slots erases its advantage
at zero persistence. At $31/32$ the delayed reports predict which
branch to use before queues build. Here the best per-slot queue-only
loss is $751/1024$ and the best pooled cost is $5/2$. The two loss
curves cross somewhere between $15/16$ and $31/32$. Each is the minimum
of finitely many continuous policy costs. These sampled values alone do not show uniqueness. A separate polynomial certificate covers the full interval.

**Free switches change the conclusion.** At $31/32$, making changes free
for everyone gives the per-slot differential rule $0.0925$ drops versus
$0.2057$ for the mixed-age loss optimum. Its pooled cost is higher,
$2.7065$ versus $2.1123$. The same drop reversal holds if only the local
rule receives free changes.

**Optimizing the ratio alone can sacrifice service.** With the paid
switches above, one per-slot policy changes routes five times, then sends
just the last offer. The exit is bad half the time. Including recovery
this costs $5/2$ attempts per delivery and loses five packets. The exact
search certifies that ratio as optimal for queue-only policies in each
row. At zero persistence the delayed controller also sacrifices throughput
to minimize the ratio, losing three packets instead of $9/4$.

## Physical and information model

- Three paths run from a source through A, B or C to a sink. Each relay
  starts empty and stores one packet. A is initially installed. Each epoch
  lasts $L$ slots. There are two epochs and one new offer per slot.
  Switching loses the current offer and uses no data attempt. The new
  route is then installed. This same price applies to local changes.
- In every other slot the first hop succeeds, even when the full relay
  then rejects the packet. After admission each nonempty relay tries its
  exit once on a separate channel, including during setup. Failed packets
  remain. Recovery delivers each remaining resident in one attempt. With
  setup losses $S$, relay rejections $R$, failed exit attempts $F$ and
  deliveries $Y$, the ledger gives $Y=2L-S-R$ and $T=2Y+R+F$ data
  attempts. Control messages are free. There is no voluntary idle action.
- An exit mask stays fixed within the epoch. Start at epoch $-3$ with
  a draw from the stationary law. Each boundary copies the mask with
  probability $p$ and otherwise redraws it. A redraw is uniform over all
  eight masks with probability $1/4$, uniform over the six nonempty proper
  live sets otherwise. All masks are possible. Every exit works half the
  time, and each pair works together with probability $3/16$.
- At each boundary from $-3$ onward, exits sample their states. Directed
  reporting paths A → controller, B → u → controller and C → v → u →
  controller take one epoch per hop. Reports arriving at a boundary are
  usable there. Installation commands have no extra propagation delay.
  The controller gets every arrived bit, its past actions and the law.
  First-hop ACKs reveal no exit state. No queue or sink feedback reaches it.
  The fresh benchmark knows the current mask at each boundary and has the
  same hold and setup rules. Neither benchmark sees the future.
- The local rule sees all queue lengths before the offer. It maximizes
  $(1-q_i)/\mathrm{ETX}_i$ with reliable first hops, so every ETX is one.
  It stays on ties if possible, then prefers A, B, C. All six fixed priority
  orders give the same drop counts in the table. This is a mandatory-choice
  differential rule. No deployed protocol is assumed.

## Exact replay

Run [relay_hold.py](../../scripts/experiments/relay_hold.py) with Python 3.12.
It enumerates $8^5$ mask histories per persistence value. The first decision
has 64 possible histories. Each branches into eight possible report updates.
For each first action the program optimizes the second action *after*
pooling indistinguishable worlds, then backs up to the first decision.
The queue-only recursion partitions compatible masks by the post-service
queue vector induced by each action. It also checks all 27 held queue
policies directly.

Pooled ratios require $\mathbb E Y>0$. At an attainable candidate
$n/d$ minimize $d\,\mathbb E T-n\,\mathbb E Y$, favoring more deliveries
on ties. A negative minimum gives a smaller attainable ratio. A policy
switching every slot can have $T=Y=0$, so the tie rule matters. Zero
with positive deliveries certifies the optimum. This linear test also
covers private mixtures.
The JSON gives all ratio tests and exact fractions. Packet-ID replay checks
all 576 held action and mask pairs per case and each selected per-slot
queue policy. Additional runs use $L=2,4$, changing both channel dwell
and reporting delays in physical slots. These are finite experiments.

## Connected nodes

- Uses [How many delayed exit bits prevent an overflow?](../proofs/probe.md)
- Uses [When reconfiguration consumes a service slot](../proofs/disruption.md)
- Uses [What is a complete transcript worth?](../sea/decisions.md)
- Enables [Three sharp crossings on the same three-relay graph](../proofs/persistence.md)
- Enables [Certifying a policy comparison on a whole interval](../proofs/polynomial.md)
- Enables [When can a private coin save attempts?](../../anchors/rate.md)
- [Research index](../../INDEX.md)
