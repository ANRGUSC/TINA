---
id: "proof-visibility"
title: "Which reports are enough to reverse the ranking?"
state: "S7"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-segments", "proof-frozen", "sea-telemetry"]
enables: ["causeway-epochs", "proof-growing", "proof-slow", "proof-slow-limit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/visibility.py", "command": "python scripts/experiments/visibility.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Which reports are enough to reverse the ranking?

Consider the three relays, unit queues, three slots per epoch, one lost
offer per switch and initially installed A. Use the same copy-or-redraw
mask process and packet timing as in [the crossing proof](segments.md).
Let $E\ge2$, $H=3E$, $m=\min(E,3)$. Write $R_E$ for optimal held
loss and $Q_E$ for optimal queue-only loss.

**For raw exit bits, a unique crossing occurs exactly when the first
decision has a bit from A and one from B or C.** Other bits can arrive
later or never. If this first information is missing, the queue-only
optimum wins strictly for every $0\le p\le1$, even if all three bits are
revealed at the next decision.

**For compressed reports, three initial messages suffice and two
cannot suffice.** Here “three” counts distinct possible values of the
entire initial transcript. The precise condition below concerns which
masks each value groups together. There are also compressed calendars
with a tie only at full persistence.

## Reporting assumptions

Start with a stationary mask at some finite epoch $-a$, $a\ge1$.
At each boundary copy the mask with probability $p$, otherwise redraw
it independently. The redraw weights are 1 on the all-dead and
all-live masks and 5 on each other mask, divided by 32.

Fix a finite report calendar before the experiment. At the decision in
epoch $t$ each arriving message can be any prescribed deterministic
function of a **single** mask sampled at a date $s$ with $-a\le s<t$.
The calendar, date and function are known. Keep every received report,
and allow omissions and different delays. A message can compress
several bits sampled at the same date. The held controller has no
queue or sink feedback. The reporting channel is free and unaffected
by actions. The queue-only controller sees just the queue history and
its actions. Both know the law.

These hypotheses allow missing paths, fixed routing of reports through
a control graph, and a one-time compressed initial report. A message
mixing several sample dates may straddle the backward simulation cut.
Adaptive delivery times or a current-mask observation need separate
arguments.

## A directed control graph

Suppose the three raw bits originate at different reporters on an arbitrary directed network. Start monitoring at clock time zero and use the first installed route at time $T$. Let $\phi_i$ be the first scheduled measurement at reporter $i$, $d_i$ its shortest directed delay to the controller, $h$ the computation time, and $b$ the delay from controller to source. Use the same time units throughout. Assume positive ages at use, no other sensors, a fixed calendar and reliable forwarding with no competing use of the links. A missing leg has infinite delay.

From [the directed information bound](../sea/telemetry.md) the first decision has received label $i$ exactly when $\phi_i+d_i+h+b\le T$. To attain the equality case send every scheduled measurement along a shortest path and retain it. No other control walk can bring an earlier bit. Under this forwarding convention the following is an exact threshold for a reversal as persistence varies,

$$
 T\ \ge\ h+b+\max\{\phi_A+d_A,\ \min(\phi_B+d_B,\phi_C+d_C)\}.
$$

This result permits unequal paths, missing sensors and a control graph different from the data graph. It assumes a feasible command path. The data paths still pass through the three unit relays. If all three reporters begin together and sample immediately, only the slower of the A report and the fastest alternative determines this threshold. The actual crossing probability can depend on all later reports.

## The full-persistence test

At $p=1$ the mask $z$ is fixed for all monitoring and traffic. Every
report is now a deterministic function of this one mask. Partition
the eight masks by equality of their **initial** transcript. Denote
this partition by $\mathcal P_0$. For each of its cells intersect the
following sets over the masks in that cell.

| Working exits | Permitted first choices for a strict crossing |
|---|---|
| Only A, A and B, or A and C | A |
| Only B | B |
| Only C | C |
| B and C | B or C |
| All or none | Any |

There is exactly one crossing $p_E\in(4/5,1)$ if and only if every
intersection is nonempty. Queue-only wins below it and held wins above
it. If any intersection is empty, queue-only wins strictly for $p<1$
and weakly at $p=1$. The endpoint equality criterion is given below.

The three singleton live masks require three different messages.
A ternary symbol encoding “first live in A, B, C order, default A”
sent from any single old date available by epoch 0 achieves the bound.
For raw bits, knowing A and B is enough. Choose A if live, B if A
fails and B is live, otherwise C. Interchanging B and C is allowed.
Without A, even seeing B and C pools the masks “B only” and “A and B”.
With A alone, “B only” and “C only” are pooled. Both failures give a
strict loss at $p=1$, as the exact costs below confirm.

## Why the endpoint suffices for the entire interval

The [refresh proof](segments.md) uses two properties of the held
observations. A choice is independent of a new mask on a redraw,
conditional on the history and that redraw flag. Also, monitoring at
a lower persistence can be simulated from monitoring at a higher one.
Both properties hold for this calendar.

For the second property fix the traffic copy probability from the
boundary into epoch 0 onward. Run the stationary prehistory backwards
from epoch $-1$. To go from monitoring copy probability $u_H>0$ to
$0\le u_L\le u_H$, retain each backward link with probability
$u_L/u_H$ until the first failure, then replace the older prefix by a
fresh stationary chain at $u_L$. The backward kernel is the forward
kernel by reversibility. Before the cut the next transition has kernel
$(u_L/u_H)K_{u_H}+(1-u_L/u_H)K_0=K_{u_L}$, and afterwards it
already has kernel $K_{u_L}$. The controller can pick the cut and
synthetic prefix privately. For a retained date it passes through
the original message. For a replaced date it evaluates the prescribed
function on the synthetic mask. Later reports from the same old date
use the same synthetic value. No unseen original bit is needed.

For clarity, let $C_E$ denote the fixed recency rule's expected drops.
Conditional on redraw flags $\delta_0,\ldots,\delta_{E-1}$ into the
traffic epochs, every fixed held policy $\pi$ satisfies
$$
 32\,\mathbb E[L_\pi-L_C\mid\delta]
 \ge -(2+m)+15\delta_0+
       8\sum_{t=1}^{E-1}\delta_t-\delta_1 .
$$
Every flag vector containing a traffic redraw has positive right side.
With monitoring law fixed, division by $p^E$ turns the expected
difference into a polynomial in $(1-p)/p$ with strictly positive
nonconstant coefficients. The lower envelope over policies inherits a
uniform strict increase in these odds. Weakening monitoring at fixed
traffic $p$ can only increase the held optimum by the simulation
above. Therefore $32(R_E-C_E)/p^E$ strictly decreases as $p$ increases
on $(0,1]$.

The simpler unconditional bound
$32(R_E-C_E)\ge -(2+m)+(8E+6)(1-p)$ is strictly positive for
$p\le4/5$. The [queue certificate](queue-epochs.md) gives
$Q_E=C_E$ on $[4/5,1]$, and $Q_E\le C_E$ everywhere. Continuity
now gives the full sign classification from the endpoint. These
arguments need no guarantee that a complete mask will ever arrive.
For $E=1$ even complete frozen knowledge costs at least $17/32$
against a queue witness costing $16/32$, so no crossover is possible.

## Optimal responses at the two information extremes

All costs in this section are multiplied by 32. The fixed-mask queue
optimum is $H+17$. Its nonempty contribution is 20, and on the dead
mask it fills three queues for a cost of $H-3$.

**Complete information from epoch 1.** For a fixed first choice $j$
and a nonempty mask $z$, let
$$
 c(z,j)=
 \begin{cases}
 {\bf1}_{j\ne A},&j\text{ works},\\
 3,&j\text{ fails}.
 \end{cases}
$$
A working route can be kept. A failed first route loses two offers
and leaves its queue full. It costs at least one further offer to
leave it, and the next full report permits a switch to a working route.
A dead mask costs $H-m$ by visiting distinct routes from the first
choice onwards. Thus the best possible subsequent information gives
exact numerator
$$
 H-m+K,\qquad
 K=\sum_{G\in\mathcal P_0}
     \min_{j\in\{A,B,C\}}\sum_{z\in G,\ z\ne0} w_z c(z,j).
$$

The full-information nonempty minimum is 15. On a proper nonempty
mask, leaving its permitted set in the table adds at least one loss
of weight 5. The all-live mask contributes at most one excess unit
and the dead contribution is already separated. If all intersections
succeed, use one permitted choice per cell forever. All nonempty
masks use a live route and cost at most 16 in total. The dead mask
stores one packet. This gives at most $H+15<H+17$ with no later
reports. If an intersection fails, $K\ge20$ and even complete later
information costs at least $H-m+20\ge H+17$.

**No later reports.** Conditional on a first cell $G$, a deterministic
controller now chooses an open-loop route sequence. Write $B_j$ for
the total weight in $G$ on which $j$ fails and $G_j$ for the weight
on which it works. On every bad route the first visit costs two
offers and all later visits cost three. A good route pays one on
entry by switching and zero for every stay. For a nonempty visited
set $J$ with $|J|\le E$, start on A if it belongs to $J$, visit
each route in one contiguous run, and allocate every repeat to a
route minimizing $B_j$ over $J$. This realizes the least possible
cost for that set. Any additional entry pays a nonnegative switch
cost on the good masks. The exact numerator is therefore
$$
 \sum_{G\in\mathcal P_0}
 \min_{\substack{J\ne\varnothing\\|J|\le E}}
 \left[
 2\sum_{j\in J} B_j+\sum_{j\in J\setminus\{A\}}G_j
 +3(E-|J|)\min_{j\in J}B_j\right].
$$
The optimum for any intermediate calendar lies between these two
extremes. For raw bit sets the exact values are

| Initially received labels | Full access from epoch 1 | No later access | Outcome |
|---|---:|---:|---|
| None | $H-m+45$ | $48E-16$ | Queue always wins |
| A | $H-m+25$ | $18E+4$ | Queue always wins |
| B or C alone | $H-m+31$ | $18E+10$ | Queue always wins |
| A and B, or A and C | $H-m+15$ | $H+14$ | One crossing |
| B and C | $H-m+26$ | $H+25$ | Queue always wins |
| A, B and C | $H-m+15$ | $H-m+15$ | One crossing |

The no-later formulas cover all $E\ge2$. For $E\ge3$ every nonempty
visited set is feasible. In each raw cell an affine candidate attaining
the minimum at three also has minimum slope. Comparing these finitely
many lines certifies the formula at every larger horizon.

## When a compressed calendar can tie only at full persistence

If an intersection fails, equality at $p=1$ holds exactly under the
following three conditions.

1. $E\ge3$.
2. $K=20$.
3. By the decision in epoch $E-2$, the cumulative transcript for the
   dead mask is different from that of every nonempty mask.

The first two conditions are forced by $H-m+K\le H+17$. At $K=20$,
every minimizing first action works on every nonempty mask in its
cell. A failure there would cost at least two extra drops of weight
5, exceeding the allowed excess of five. Thus any later switch on a
nonempty mask incurs a strict additional cost. On the dead mask the
controller must store all three packets. It must make its first change
by epoch $E-2$ to leave time for a second distinct change. That change
requires a transcript already excluding all live possibilities.
Conversely, once dead is isolated by this date, two final changes on
the dead branch fill the two remaining queues without altering any
nonempty cost. This proves necessity and sufficiency.

For example use bit 0 for A, bit 1 for B and bit 2 for C. The initial
partition $\{\{0,1\},\{2,3\},\{4\},\{5\},\{6\},\{7\}\}$ forces one
extra weighted cost of five by choosing B on masks 2 and 3. An extra
bit distinguishing 0 from 1 by epoch $E-2$ permits equality. Waiting
one epoch longer makes the queue optimum strictly better.

## Refinement and replay

If one entire report stream can be converted causally to another,
the more informative stream weakly lowers optimal held loss for
each $p$. Examples include earlier delivery of the same dated messages,
additional messages and a same-date encoding that refines another.
If both have crossings, the more informative one crosses at a weakly
smaller $p$. If the weaker one crosses, so does the stronger. Merely
refining the initial partition on frozen masks controls the endpoint
classification. It need not simulate the other stream off the endpoint.

Run [visibility.py](../../scripts/experiments/visibility.py). It computes the two exact
responses and checks them against a packet-based Bellman recursion.
The recursion pools compatible masks before choosing an action and
splits them only on receipt of a new message. The script checks all
255 nonempty mask sets, all eight raw first-label subsets, all 775 raw
first-receipt calendars for $E=2$ through 6, and every initial partition
of eight masks up to renaming messages.

| Initial partition type | Count | Consequence |
|---|---:|---|
| All intersections succeed | 451 | One crossing for any later calendar |
| $K=20$ | 220 | Only a possible endpoint tie |
| $K>20$ | 3,469 | Strict queue victory everywhere |

Of the 451 successful partitions, 18 use exactly three messages.
For the 220 boundary partitions the replay also checks all 128 binary
refinements up to symbol exchange at epoch 1 of $E=3$, including the
constant message. These 28,160 comparisons test the exact dead-mask
deadline. The all-horizon conclusions use the algebraic arguments
above, separately from these finite replay checks.

## Connected nodes

- Uses [One crossing at every horizon of at least two epochs](segments.md)
- Uses [How many offers make a frozen report useful?](frozen.md)
- Uses [Which measurements can influence this command?](../sea/telemetry.md)
- Enables [When does local routing beat the best held route?](../../causeways/epochs.md)
- Enables [How the crossing moves when reporting delays grow with the horizon](growing.md)
- Enables [An old third report can move the limiting crossing](slow.md)
- Enables [A limiting crossing with two fast reports and one slow report](slow-limit.md)
- [Research index](../../INDEX.md)
