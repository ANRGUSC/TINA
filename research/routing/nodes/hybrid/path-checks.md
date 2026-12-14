---
id: "hybrid-paths"
title: "Which assumptions make the single-path gap disappear?"
state: "S6"
track: "hybrid"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-line"]
enables: ["causeway-graphs"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/paths.py", "command": "python scripts/experiments/paths.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Which assumptions make the single-path gap disappear?

These are finite [FIFO event replays](../../scripts/experiments/paths.py). The replay checks FIFO packet IDs, paths, and attempt counts at every integer $2\le L\le32$. There are $L$ queues indexed from zero, each with $k=2L$ places. Put $n=L^2$, $B_i=L-i$, $E_i=2L-i$, and $b=\sum B_i=L(L+1)/2$.

Give every edge one serial opportunity per frame. In each outage frame offer one packet, sweep from source to terminal, then try the failed exit if eligible. During recovery offer nothing, try the live exit, then sweep backward. Charge one per actual transmission, including failures and post-ACK losses. Idle opportunities are free. Prime all policies from empty with $n+b$ frames per phase. Repeat with $n$ frames per phase, preserving all queues.

| Warm period | Delivered $Y$ | Attempts $T$ | $T/Y$ | IDs offered and delivered in this period |
|---|---:|---:|---:|---:|
| Pressure | $n$ | $(L+1)n$ | $L+1$ | $n-b$ |
| Eager, ACK before admission | $k$ | $Ln+k$ | $L^2/2+1$ | $k$ |
| Eager, skip full receivers | $n$ | $(L+1)n$ | $L+1$ | $n$ |

Pressure sends when $q_i>q_{i+1}+1$ and exits when $q_{L-1}>1$. A unit added to an internally stable profile crosses exactly the initial run of edges whose old gradient was one. It restores each sender and stops at the first slack edge or the terminal. This keeps the profile stable and bounded by $E$. A full source forces equality with $E$, so priming fills it. A live exit propagates a deficit backward by the same argument, preserving $q\ge B$. A stable profile above $B$ must have a legal exit until it equals $B$. Thus $n$ departures return $E$ to $B$, without flushing. From $B$ the first warm offer reaches the terminal and raises it to two, so **all $n$ failed exits count**, even at $L=2$. Each internal edge carries $n$ units by conservation. FIFO releases every old ID and retains the newest $b$ for just one more period.

Eager sends all $n$ packets over $L-1$ internal edges and loses $n-k$ after the final internal ACK. The delivery factor $L/2$ and the cost factor $(L^2/2+1)/(L+1)$ both diverge. Raw pressure attempts exceed eager by $n-k$. With a free full-receiver guard, eager fills a downstream suffix and drains all $n$. Retaining the sender after a charged refusal also delivers $n$ but adds $\sum_{t=0}^{n-1}\lfloor t/k\rfloor$ attempts.

## Timing checks

- A single fixed forward order works in both phases for all three rows over the lengths tested. In recovery write $x_i=q_i-B_i$. Pressure moves precisely when $x_i>x_{i+1}$ and exits when $x_{L-1}>0$. Excess remains nonnegative. If any remains, the rightmost positive entry reaches the exit across the zero suffix within the sweep. For guarded eager the same argument applies to the rightmost nonempty queue.
- From empty with only $n$ offers, pressure reaches $B$ after the first $b$ offers. It delivers $n-b$ at cost $4(L+1)/3$, including work on residents. At $L=2$ it delivers one at cost four while eager delivers four at cost three.
- After two consecutive recoveries limited to $k$ frames, both deliver $k$ per period. In the second period pressure rejects $n-k$ at entry while eager loses $n-k$ at the terminal. At $L=32$ both deliver 64, yet pressure delivers no ID from the current period.

## Connected nodes

- Uses [An unbounded gap on a single path](../proofs/line.md)
- Enables [How much traffic fits during an outage?](../../causeways/graphs.md)
- [Research index](../../INDEX.md)
