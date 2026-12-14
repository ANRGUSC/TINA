---
id: "anchor-rate"
title: "When can a private coin save attempts?"
state: "S0"
track: "anchor"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["direct-relay-hold", "proof-pooled-floor", "sea-epoch"]
enables: ["direct-held-support", "sea-rate-general", "proof-held-rate", "sea-rate-dual", "direct-rate-memory", "oracle-rate", "proof-rate-frozen", "proof-rate-special"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "anchors/scripts/rate_anchors.py", "command": "python anchors/scripts/rate_anchors.py", "last_exit_code": 0}]}
extension_hooks: []
---

# When can a private coin save attempts?

**Three offers suffice.** At a required delivery fraction of $3/4$,
a queue sender can spend $575/216$ attempts per delivery. Every feasible
deterministic queue rule spends at least $107/40$.

Use the [three-relay model](../nodes/direct/relay-hold.md) with $H=3E$
offers and copy probability $p=1-c/E$. A, B and C have bits $1,2,4$.
The redraw weights in live mask order are $(1,5,5,5,5,5,5,1)/32$.
Start empty on A. Changing route loses an offer. Residents try to
exit after admission, even during setup. Recover them once at the end.
The held sender sees reports aged $(1,2,3)$ and commands three slots
at a time. The queue sender sees only pre-offer queues and its own
actions. Write $(y,t)=(\mathbb E Y,\mathbb E T)$ for expected deliveries
including recovery and expected attempts. Minimize $t/y$ subject
to $y\ge\rho H$. A private coin is independent of all masks.

## 1. Check feasibility before dividing

Take $E=c=1$. The held sender's reports are independent of traffic.
Staying gives $(2,13/2)$ and switching gives $(3/2,9/2)$. Each is
the average of a live and a blocked case. At $\rho=1/2$ switching
attains cost $3$, while maximizing deliveries costs $13/4$.
At $\rho=3/4$ even the best held sender falls short.

The queue maximum is $5/2$. Changing first loses one offer. Staying
loses at least the second offer if A fails. Stay on success and
otherwise switch to B and stay to attain the bound. Thus $\rho=9/10$
is infeasible for both classes.

## 2. The three-offer coin

Keep $E=c=1$. A deterministic queue rule delivering at least $9/4$
must stay first. After success it must admit both remaining offers,
and after failure it must change then admit. Sacrificing another
offer on either branch costs at least $1/2$ in expectation. For the
second choice B or C, the three events of success on A, success only
on the second try, and two failures have weights $16,10,6$ out of 32.
Their attempts are $6,7,8$. This gives $(5/2,107/16)$.

The other useful policy changes twice and stays once for
[$(1,5/2)$](../nodes/proofs/floor.md). The exact lower boundary
connects the origin and these two points in order of increasing $y$.
Choose the delivery maximizer with probability $5/6$ and the
one-packet rule otherwise. The mean pair is $(9/4,575/96)$.
Dividing gives $575/216<107/40$. Requiring the floor separately
on both branches would exclude the optimal coin.

## 3. A different first route on a frozen dead mask

Take $E=2,c=0$. The held reports reveal the whole mask. Use A if
live, otherwise switch to a live exit and keep it whenever possible.
On the all-dead mask compare two commands per run using the
[slot ledger](../nodes/sea/epoch.md).

| Commands | Changes | Rejections | Failed exits | Deliveries | Attempts |
|---|---:|---:|---:|---:|---:|
| AA | 0 | 5 | 6 | 1 | 13 |
| BA | 2 | 2 | 7 | 2 | 13 |

With BA the B resident fails on slots two through six, including
the second change. A fails twice. Substituting BA raises $32y$ from
172 to 173 at unchanged $32t=355$. Enumerating the nine command pairs
per mask confirms joint optimality for deliveries and ratio. Even
$\rho=9/10$ is feasible since $173/32>27/5$.

For queues the positive lower vertices are $(32,80)$ and $(169,460)$
in units of $1/32$. Trying A, B, C until success and changing every
slot once all fill attains the latter. The floor $9/10$ is infeasible.
At $3/4$ the optimal coin gives that second rule weight $112/137$
and costs $1115/411$ per delivery, below $460/169$ at maximum service.

## 4. A redraw splits the queue boundary

Keep six offers and set $c=1/8$, so $p=15/16$. Here are all positive
queue vertices. The last two edges buy just $33/8192$ extra mean
deliveries for $156/8192$ extra mean attempts.

| $8192y$ | $8192t$ | Slope from previous vertex |
|---:|---:|---:|
| 8192 | 20480 | $5/2$ |
| 42991 | 117337 | $96857/34799$ |
| 43021 | 117457 | $4$ |
| 43024 | 117493 | $12$ |

At $\rho=3/4$ randomize between the first two rows, taking the
second with probability $28672/34799$. The optimum is $94666/34799$.
A line from the first to the last row misses this improvement.
At $c=1$ the same floor falls between $(2560,6848)$ and
$(5135,14297)$ in units of $1/1024$, giving $513893/185400$.

## Replay

Run [rate_anchors.py](scripts/rate_anchors.py) with Python 3 for exact
JSON. A null floor result means infeasible. The queue recursion groups
all compatible traffic paths by the next observed queue vector after
each candidate action. It sums weighted continuations before comparing
actions. It charges first hops and occupied exits directly and adds one
attempt and delivery per terminal resident.

Starting from the origin and the cheapest delivery maximizer, test
each chord of slope $s$ by minimizing $t-sy$, favoring larger $y$ on
ties. If the right endpoint wins, the chord supports the attainable
set. Otherwise split at the improving point and repeat. Private coins
fill each certified edge. Since the queue boundary is convex through
the origin, $t/y$ along it is nondecreasing, so the smallest feasible
$y$ suffices. These finite tests make no assumption about later horizons.

## Connected nodes

- Uses [A change in the ranking on three relay paths](../nodes/direct/relay-hold.md)
- Uses [Five halves is sharp only with at most one delivery](../nodes/proofs/floor.md)
- Uses [What one held relay command costs](../nodes/sea/epoch.md)
- Enables [How much an extra held delivery costs](../nodes/direct/held-support.md)
- Enables [A limiting delivery and transmission region on finite networks](../nodes/sea/rate-general.md)
- Enables [The least pooled cost of a held route at a delivery floor](../nodes/proofs/held-rate.md)
- Enables [One supporting line certifies a delivery floor](../nodes/sea/rate-dual.md)
- Enables [Are latest queue tests sufficient at every transmission price?](../nodes/direct/rate-memory.md)
- Enables [Raising the delivery floor can reverse the cost ranking](../nodes/oracles/rate.md)
- Enables [Exact attempt costs at every frozen delivery floor](../nodes/proofs/rate-frozen.md)
- Enables [From packet transitions to two optimal private coins](../nodes/proofs/rate-special.md)
- [Research index](../INDEX.md)
