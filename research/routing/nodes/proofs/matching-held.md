---
id: "proof-matching-held"
title: "The full cost and delivery boundary for a held matching on any bipartite graph"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-16"
depends_on: ["proof-ledger", "proof-matching-queue", "proof-held-rate"]
enables: ["proof-aged-graph", "causeway-rate", "proof-joint-graph", "oracle-rate-audit", "proof-spare-held", "proof-spare-plateau", "proof-multi-mixed", "proof-return-delay", "proof-age-structure", "sea-age-cycles"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/MatchFlow.lean", "theorems": ["Routing.MatchFlow.boundary", "Routing.MatchFlow.packet", "Routing.MatchFlow.marginal", "Routing.MatchFlow.history", "Routing.MatchFlow.telescope", "Routing.MatchFlow.aggregate", "Routing.MatchFlow.lower", "Routing.MatchFlow.upper", "Routing.MatchFlow.packet_totals", "Routing.MatchFlow.flags", "Routing.MatchFlow.prices", "Routing.MatchFlow.lane_prices", "Routing.MatchFlow.matched", "Routing.MatchFlow.matched_total", "Routing.MatchFlow.drain", "Routing.MatchFlow.rescale"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/matching_held.py", "command": "python scripts/experiments/matching_held.py", "last_exit_code": 0}]}
extension_hooks: ["H63"]
---

# The full cost and delivery boundary for a held matching on any bipartite graph

A controller allowed to leave sources idle can pay exactly
$1+1/s$ attempts per delivery throughout the limiting capacity
region when all relay exits have marginal availability $s$ and
their reports arrive quickly compared with a redraw time. **This
holds even when the exits interfere in correlated groups.**
With different availabilities there is a linear cost per edge.
The region and costs below give a finite optimization problem with
no growing history tree.

This changes the action menu of the [three-relay comparison](held-rate.md).
Here an idle command holds for an entire epoch and leaves all
residents retrying. In particular an all-dead report can be answered
with a silent source. The [queue comparison](matching-queue.md)
also permits genuine idling.

## Network, clocks and objective

Use any finite bipartite graph from saturated sources to unit relay
buffers. Each source has one offer per slot. The controller chooses a
matching or any submatching including the empty one. Keep it for
$b\ge2$ slots. Each matched source transmits every slot, except
possibly its first slot lost to setup on changing or resuming a
route. A full relay rejects the attempted first hop. An empty one
admits. All occupied relays then try an exit, including newly admitted
packets. An exit succeeds exactly on live slots. Start empty, and
drain each final resident in one attempt. Unsent offers count against
the rate. The same counts apply to a saturated source that retains
an unsent head packet and discards subsequent overflow.

The mask of live exits has stationary law $\mu$ with marginal
$s_j>0$ at relay $j$. At each epoch independently, with probability
$r$ redraw the entire mask from $\mu$, otherwise copy it. No changes
occur within an epoch. There are $H=bE$ slots. The controller gets
positive integer age reports, possibly different for every exit and horizon, fixed within a run.
It remembers its commands and private randomness. No information
from the current innovation arrives before its command. We assume
stationary monitoring before traffic. One may instead wait for
reports at a loss of at most $a/E$ per source in normalized throughput for
maximum age $a$.

Let $x_{ij}$ be expected deliveries per slot admitted across edge
$ij$, including those delivered in recovery. Put $y=\sum x_{ij}$
and let $t$ count mean data attempts per slot on both hops. For
each live set $z$ let $P(z)$ be the convex hull of edge incidence
vectors of matchings into $z$, including zero. Define
$$
 \mathcal P=\left\{\sum_z\mu(z)v_z:\ v_z\in P(z)\right\},
 \qquad C_j=2+(1-s_j)/s_j.
$$

**Theorem.** Take $r\to0$, $Er\to\infty$, $ar\to0$, with graph,
$b$ and law fixed. All limiting delivery vectors are in $\mathcal P$,
and for each $x\in\mathcal P$ the least limiting $t$ is
$$
 \boxed{t_{\min}(x)=\sum_{ij} C_j x_{ij}.}
$$
The converse even grants the whole strict past, including queues.
Achievability uses just a dated snapshot. Point and cost errors are
$O(ar+1/(Er))$. For source floors $g_i$ with positive total and a
strictly feasible vector, the finite optimum converges at this order to
$$
 \min_{x\in\mathcal P,\ \sum_j x_{ij}\ge g_i}
 \frac{\sum_{ij}C_jx_{ij}}{\sum_{ij}x_{ij}}.
$$
For just a total floor require $\sum x_{ij}\ge g$ instead. Given a
trial ratio, subtract it from each cost and solve the linear problem
to test its sign. For a boundary floor the vector assertion permits
a vanishing shortfall. Feasibility at every finite horizon does not
follow.

## One conservation equation per relay

Focus on a relay. Before epoch $n$ let $K_n$ indicate occupancy and
$A_n$ selection of an initially empty relay. Let $B_n$ indicate
$A_n=1$ on a **copy of a failed exit**. Denote averages over epochs
and randomness by bars. If the new mask is live the relay ends empty.
Otherwise it ends full exactly if initially full or selected. Even a
switch leaves at least one first hop. Old residents always face failed
exits on copies. Thus, with $s=s_j$,
$$
 \mathbb E K_{n+1}=(1-rs)\mathbb E K_n+
                 r(1-s)\mathbb E A_n+\mathbb E B_n ,
 \qquad
 \bar K=\frac{1-s}{s}\bar A+
          \frac{\bar B}{rs}-\frac{\mathbb E K_{E+1}}{Ers}.
 \tag{1}
$$
Here $K_1=0$. One can extend the stationary clock to the epoch before
traffic. The independence needed for (1) is of the new draw and flag
from the command and past. Within a draw the exit bits can be dependent.

Write $y_j=\sum_i x_{ij}$, and $f_j,l_j$ for failed exits and
first-hop rejections per slot. A relay initially full can admit
only on a redraw. Its $b$ service attempts all fail on a copy.
Consequently $y_j\le\bar A+r$ and $f_j\ge\bar K-r$. For the reverse
estimate failure in an initially empty relay can begin only at an
occupancy increase, of which there are at most one plus the number
of redraws. Thus $f_j\le\bar K+r+1/E$. The
[packet ledger](ledger.md) and (1) imply, for **any** held policy,
$$
 t\ \ge\ \sum_{ij} C_j x_{ij}
      +\sum_j\left(l_j+\frac{\bar B_j}{rs_j}\right)
      -\sum_j\left(\frac r{s_j}+\frac1{Ers_j}\right).
 \tag{2}
$$
Every traffic slot's admissions into live relays form a matching.
At most one blocked admission per relay occurs in each constant
segment. Deleting those admissions leaves a vector in $\mathcal P$
with total change at most $d(r+1/E)$ for $d$ relays. This proves
both converses.

## A policy attaining every point

For each mask choose a random matching with expectation $v_z$,
sampling the entire table **once** at startup independently of the
environment. At date $n$ use the matching for the complete mask
at date $n-a$. A faster report can be saved. The predicted matching
is legal for the current mask except on an event of probability at
most $ar$. A change after startup requires a redraw at $n-a$.

Away from changes, a selected relay that is currently live is empty
at the start unless the current epoch is a redraw. Thus the
differences of $x$ from its target and of each $\bar A$ from $y_j$,
and the rejection rates, are $O(ar+1/E)$. To use (1) one needs a
**smaller** error for copied failures. After startup $B_n=1$ requires
both of these events.

* The matching changed. Otherwise this selected relay would already
  be full on the copied failure. This requires a flag at $n-a$.
* At least one redraw followed the date of that complete report.
  The selected exit was live at the report.

The flag and later flag window are independent, so
$\bar B\le ar^2+1/E$. Substitution gives the claimed cost errors.
A strictly feasible vector can be mixed in with probability of the
same order to repair interior floor constraints. Conversely the
deletion used above changes the constraints by $O(r+1/E)$, and the
same repair bounds the limiting problem by the finite one up to that
order. Positive total demand keeps denominators away from zero.

## A consequence for graph design

Under independent common-$s$ bits with $0<s<1$ at a redraw, compare with
[queue feedback alone](matching-queue.md). Let $m$ be the maximum
matching size and $d'$ the number of nonisolated relays. Both
controllers can pay $1+1/s$ through total rate $sm$. Above it,
and below $\mathbb E M_{\mathbf 1}(X)$, the held controller is
strictly cheaper than **every** feasible queue-only controller.

That interval is nonempty exactly when $d'>m$. A fixed maximum
matching already gives the mean $sm$ by retaining its live relays.
On a singleton live set outside it a different matching strictly
improves service, an event of positive probability. If $d'=m$ the
fixed matching can serve all usable live relays. Thus topology alone
decides whether this high-demand interval exists in the stated
model. [Slower reports](aged-graph.md) can reverse the comparison.

## An explicit frontier when the floor is on total service

Order the $d$ relays by decreasing $s_j$, breaking ties arbitrarily.
Let $R_k$ be the expected maximum matching size into the live
members of the first $k$ labels, with $R_0=0$. At limiting total
delivery rate $0<g\le R_d$, the least attempts per delivery are
$$
 \boxed{\frac1g\sum_{k=1}^d C_k
                  [\min(g,R_k)-\min(g,R_{k-1})].}
$$
This is also optimal under a limiting lower bound $g$ since it
averages successive quantities at nondecreasing prices. In a
particular live set add the relays in this order. If the matching
can be enlarged, flip an augmenting path, preserving every relay
already covered. This gives simultaneous maximum counts on all
prefixes. Take whole successive increments until reaching the
target, mixing the last two prefix rules at startup to hit it
exactly. Conversely, no allocation with total $g$ can exceed
$\min(g,R_k)$ on any prefix. Summation by parts against the ordered
prices proves the lower bound.

For example let the first source reach A,B and the second B,C.
On masks in binary order with A least significant use weights
$(3,0,1,4,0,2,5,9)$. In order B,C,A the three cumulative delivery
rates are $19/24,35/24,41/24$. The optimum at one delivery per
slot is $37/16$ attempts per delivery. The
[matching calculator](../../scripts/experiments/matching_held.py)
checks 768 supporting values against independent subset enumeration
over every two-source, three-relay graph and three mask laws.

## What the packet proof checks

[MatchFlow.lean](../../lean/Sea/MatchFlow.lean) works one relay at a
time. A matching supplies at most one offer per slot there. An active
relay gets one every slot except possibly the first. An inactive relay
still serves its resident. For any $b\ge2$, `boundary` and `packet`
derive the terminal occupancy and slot counts. Theorems `packet_totals`
and `drain` account for the terminal attempt per resident, assuming
empty initial queues and conservation at the internal boundaries.
With $G$ active live epochs, $Z$ of those losing their first offer to
setup or an entering resident, and $X$ admissions into blocked relays,
`matched_total` gives $Y+Z=bG+X$. Setup and a resident together count
once in $Z$.

Use integer weights $C,R$ for copy and redraw, $L,H$ for live and
blocked on redraw. Put $D=(C+R)(L+H)$, $U=RL$, $V=RH$. Write $K$
for the sum of mean entering occupancies, $A$ for the sum of mean
activations on empty relays, and $K_0,K_e$ for the initial and final
means. Let $B$ be $C(L+H)$ times the expected number of activations
on empty relays whose **old** mask is blocked. Conditional on the past
the redraw must have its stated marginal. An entering resident requires
a blocked old exit. Under these hypotheses `marginal`, `history` and
`telescope` give
$$
 D K_e+U K=D K_0+V A+B.
$$
A first epoch without an old mask can be accounted for separately.

Let $N$ bound releases of entering residents, $S$ count lost setups
and $J_*$ bound rejections, all in expectation. Theorem `flags` checks
that a release needs a redraw. Theorem `prices` gives
$$
\begin{aligned}
 (2U+V)Y &\le UT+bD K_e+(U+V)bN,\\
 UT &\le (2U+V)Y+b(D K_0+B)+(U+V)bX+VS+U J_* .
\end{aligned}
$$
For $U>0$ the price is $2+H/L$. Theorem `aggregate` sums balances
with common weights. Theorems `rescale` and `lane_prices` allow
different live marginals by clearing the denominators of the lane
prices. These are finite, integer-weighted results. The matching
construction, the independence of the current redraw from the chosen
action and estimates on tracking errors belong to the application.

## Connected nodes

- Uses [Account for every attempt on arbitrary directed walks](ledger.md)
- Uses [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Uses [The least pooled cost of a held route at a delivery floor](held-rate.md)
- Enables [A graph scaling law for stale reports](aged-graph.md)
- Enables [The price of a delivery guarantee](../../causeways/rate.md)
- Enables [One spare relay gives simultaneous improvements at large report ages](joint-graph.md)
- Enables [Replaying the delivery-floor and graph results](../oracles/rate-audit.md)
- Enables [A short reservation gives the exact price crossing for one spare relay](spare-held.md)
- Enables [At a finite report age, stale information stops saving transmissions](spare-plateau.md)
- Enables [Which delays actually cost throughput?](multi-mixed.md)
- Enables [Adding a relay can more than double the delay needed for a joint win](return-delay.md)
- Enables [When dated reports determine capacity](age-structure.md)
- Enables [One cycle controls all finite horizons](../sea/age-cycles.md)
- [Research index](../../INDEX.md)
