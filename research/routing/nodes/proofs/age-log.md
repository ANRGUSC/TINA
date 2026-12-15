---
id: "proof-age-log"
title: "The queue price near the entrance ceiling"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 1
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-age-scale", "proof-age-many"]
enables: ["proof-age-joint", "proof-tree-clk"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_log.py", "command": "python scripts/experiments/age_log.py", "last_exit_code": 0}]}
extension_hooks: []
---

# The queue price near the entrance ceiling

**Approaching the queue ceiling costs logarithmically many attempts per delivery.** The sender maintains a stock of blocked relays. Each one gives an independent chance of seeing a discharge at the next draw. A discharged relay has a working exit, and its entrance still works with probability $u$.

Use the [parallel two-link queues](age-many.md) and [simultaneous limit](age-scale.md). The $d$ routes have independent entrance and exit bits with probabilities $0<u,v<1$ on each common redraw. The sender sees pre-slot queues, uses at most one entrance per slot and gets no receipt, report or redraw flag. Each occupied relay tries its exit every slot, including the slot of admission. Start empty and include successful terminal drains. Keep $b\ge2$ slots per epoch fixed while $d\to\infty$, $r\to0$ and $Er\to\infty$ over $E$ epochs.

Let $P_Q(\rho)$ be the infimum of limiting superior prices over policies with limiting inferior delivery rate at least $\rho$. Price divides expected total attempts by expected deliveries. Take the traffic limit at a fixed floor before varying the floor. With natural logarithms the result is

$$
 \boxed{\displaystyle
 P_Q(u-\varepsilon)=
 \frac{\log(1/\varepsilon)}{u\,|\log(1-v)|}+O_{u,v}(1)
 \qquad(\varepsilon\downarrow0).}
$$

## A policy with at most one extra resident

Fix $1\le k<m\le d$ and use only the first $m$ routes. Keep a cyclic probe pointer starting at label one. After each slot compare consecutive pre-slot occupancies. If any relays went from full to empty, remember the least such label, replacing the old one. Otherwise retain the remembered label, initially absent.

* Below $k$ residents, probe the indicated label if empty, otherwise idle. Advance the pointer in either case.
* At $k$ residents, serve the remembered label if present and empty. Otherwise serve the least empty label.
* At $k+1$ residents, idle.

Only a probe step advances the pointer. The count never exceeds $k+1$. A slot with an entry attempt starts with at most $k$ residents and incurs at most $k+1$ exit attempts. Thus attempts per traffic slot including the drain are at most $k+2+(k+1)/(bE)$.

Let $R$ be the event that at least $k$ of the $m$ labels have a live entrance and a dead exit on a fresh draw. The probability that $R$ fails is
$p_m=\Pr\{\mathrm{Binomial}(m,a)<k\}$ with $a=u(1-v)$.
On a stretch between draws all discharges of old residents occur in the first sweep. From then on the count cannot fall. If $R$ holds and the stretch lasts at least $m+1$ slots, the count reaches at least $k$ by the end of slot $m+1$. Indeed, if still below $k$ after the opening, the next $m$ probe steps cover all labels unless the threshold is reached sooner. Every live entrance with dead exit that is probed or already full contributes a resident.

Suppose at least one old resident discharges in the first sweep. A start at $k+1$ idles, and a start at $k$ or below can add at most one packet. Either way the sweep leaves at most $k$ residents. The new remembered label has a live exit and stays empty after every sweep. Once the count reaches $k$, serving this label keeps the count exactly $k$. Thus if $R$ holds and there was an opening discharge, the policy serves this label **from slot $m+2$ onward**. Conditional on the past, the calendar, the current exits and the entrances behind dead exits, the opening discharge, $R$ and all queue changes are determined. The remembered label's entrance on this draw remains independent Bernoulli $u$. This gives expected service $u$ in each such slot even after many uses of the same label.

## A finite guarantee

Write $L=\lceil(m+1)/b\rceil$ and $B=1+(E-1)r$. The policy's expected deliveries per slot satisfy

$$
 y\ \ge\ u\left[1-(1-v)^k-2p_m-(L-1)r-\frac1{Er}-\frac{LB}{E}\right].
$$

At epoch $n$, the probability that the current stretch has a completed predecessor of at least $L$ epochs is
$$
 \sum_{s=L+1}^{n}r(1-r)^{n-s}(1-r)^{L-1}
 =\big[(1-r)^{L-1}-(1-r)^{n-1}\big]_+ .
$$
Here $s$ is the current draw date, with startup counted as the first draw. Averaged over $n$, the missing probability is at most $(L-1)r+1/(Er)$. Conditional on the calendar, charge at most $2p_m$ for either draw lacking enough blocked labels. If the predecessor lasts at least $L$ epochs and satisfies $R$, the new draw starts with at least $k$ residents. The chance of no discharge is then at most $(1-v)^k$ **before** conditioning on $R$ for the current draw. The union bound needs no independence between these two exceptions. Charge the first $L$ epochs of every stretch to cover the opening and probes. The remaining service estimate proves the bound.

For each fixed $k$, choose $m=\min(d,\lceil r^{-1/2}\rceil)$ once this exceeds $k$. Then $p_m\to0$ and $LB/E\to0$. This attains at least $u[1-(1-v)^k]$ with limiting superior attempts per slot at most $k+2$.

## Matching the lower bound

Put $D=|\log(1-v)|$ and $h=uv/(1-a)<u$. For $0<\varepsilon<u-h$,

$$
 2+\frac{\log((u-h)/\varepsilon)}{uD}
 \ \le\ P_Q(u-\varepsilon)\
 \le\ \frac{2+\lceil\log(u/\varepsilon)/D\rceil}{u-\varepsilon}.
$$

For the lower bound take a convergent subsequence of rates and failed exit counts per slot under any bounded price. The [inventory and discharge bound](age-scale.md) forces the limiting failed exit rate to be at least $\log((u-h)/\varepsilon)/D$. Each delivery also requires two successes, and the delivery rate is at most $u$. For the upper bound take $k=\lceil\log(u/\varepsilon)/D\rceil$ in the policy. The two bounds differ by a bounded amount as $\varepsilon$ decreases.

## Exact checks

[age_log.py](../../scripts/experiments/age_log.py) enumerates all $2\le m\le4$, $1\le k<m$, initial occupancies of size at most $k+1$, pointer positions, remembered labels including absence, and current masks. Of 226,944 cases, 66,996 satisfy $R$. Of those, 33,064 have an opening discharge, including 19,360 starting at $k+1$. The script checks the attempt bound, the first sweep, the threshold by slot $m+1$, and the fixed choice from slot $m+2$ with either entrance outcome. It also checks invariance of queue observations under flipping the entrance bits on live exits.

## Connected nodes

- Uses [Growing the route pool changes the delay threshold and the cost of using it](age-scale.md)
- Uses [How much can queues reveal on many parallel routes?](age-many.md)
- Enables [One queue policy beats both held optima below a mean redraw interval](age-joint.md)
- Enables [Independent clocks let queues approach live service](tree-clk.md)
- [Research index](../../INDEX.md)
