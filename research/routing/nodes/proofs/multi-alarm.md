---
id: "proof-multi-alarm"
title: "How much can a whole graph gain from being told that interference changed?"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-multi-graph", "proof-multi-cross", "proof-spare-circuits", "proof-multi-twin"]
enables: ["causeway-multi", "proof-return-flag"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/MultiAlarm.lean", "theorems": ["Routing.MultiAlarm.heaviest", "Routing.MultiAlarm.constant", "Routing.MultiAlarm.separate", "Routing.MultiAlarm.thinning", "Routing.MultiAlarm.entry", "Routing.MultiAlarm.survival", "Routing.MultiAlarm.average", "Routing.MultiAlarm.support", "Routing.MultiAlarm.price", "Routing.MultiAlarm.bernoulli", "Routing.MultiAlarm.halve", "Routing.MultiAlarm.threshold", "Routing.MultiAlarm.fair", "Routing.MultiAlarm.bounded"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/multi_alarm.py", "command": "python scripts/experiments/multi_alarm.py", "last_exit_code": 0}]}
extension_hooks: ["H74"]
---

# How much can a whole graph gain from being told that interference changed?

On any fixed bipartite matching graph there is a uniform bound on the advantage of a perfect change flag over the queue observations alone. At fixed success probability and fixed price weight, the loss per matching position is at most of order **$\log M/M$** as the matching rank $M$ grows. The comparison first takes the rare-redraw limit for each graph. The graph can have arbitrarily many more labels than positions.

Use the [hidden graph program](multi-graph.md) with iid bits of common working probability $s\in(0,1)$ on every fresh mask. There are $b\ge2$ slots per epoch, optional idling, automatic retries and free rematching. Let $G^+(\lambda)$ and $G^-(\lambda)$ be the limiting maxima of $\lambda y-f$ with and without a flag after the opening slot respectively. Both senders choose the opening matching **before** the possible innovation. Both observe all queue occupancies. For every integer $1\le k\le M$, put $\delta=\max(s,1-s)^k$. Then
$$
 0\le G^+(\lambda)-G^-(\lambda)
 \le(\lambda+1)k+(\lambda+1/s)M\delta,\qquad\lambda\ge0.          \tag{1}
$$
In fact one can take a flagged optimum with coordinates $Y_v,F_v$ and find a queue-only point satisfying
$$
 y\ge Y_v-k-M\delta,\qquad f\le F_v+k+M\delta/s.                   \tag{2}
$$
If $k$ comparison labels are available on an independent set of additional sources and one prices just the original traffic, both additive $k$ terms disappear. Their compulsory tests reveal the same information without taking a position from the original graph. When all traffic is counted, their costs must of course be included.

For fair bits $k=\lfloor\log_2 M\rfloor+1$ works and $M\delta\le1$. More generally take $k=h(\lfloor\log_2 M\rfloor+1)$ for an integer $h\ge\max(s,1-s)/\min(s,1-s)$. For small $M$ where this exceeds $M$, use $G^+-G^-\le\lambda M$ from silence and the rank bound. At large scale, neither the number of graph components nor the number of spares appears in (1).

## Turning queues into a signal

Pick any matchable set $T$ of $k$ labels. Test every member of $T$ on every opener and in every settled slot, using a first hop when vacant and the automatic retry otherwise. In bounded scan and recovery epochs suspend the first hops to $T$ after opening as necessary. Slot two can then probe any one nonreserved label by itself. Every resident still retries, and the mask is constant throughout the epoch. The vector after the opener gives their current failure bits. A change proves a redraw. Given old vector $v$, its probability of reappearing on a redraw is $m_v\le\delta$. On a visible change accept an alarm with probability $(1-\delta)/(1-m_v)$ using an independent coin. Otherwise give no alarm. Conditional on all the past and on every fresh bit outside $T$, each redraw now raises an alarm with the same probability $1-\delta$. A copy cannot raise one. The observed vector always updates, including on a discarded change. Only the alarm is sent to the virtual rule.

Simulate an optimal flagged program in which the only redraws are the accepted alarms. Its labels in $T$ are sampled privately at initialization and at each alarm, independently of everything else. Outside $T$ it uses the actual mask at each alarm and ignores any disagreement at other times. The resulting virtual law has redraw probability $r(1-\delta)$ and iid fresh masks. This includes the bias correction for nonuniform vector probabilities. Using the actual $T$ outcomes as the virtual bits at an alarm would generally be incorrect.

## Tracking the program while paying for every real retry

With flags the [optimal holding rule](multi-graph.md) has the following form. On a settled mask it tests all failed residents $F$ and opens with a matchable working set $A$. After the opener it uses a **fixed** basis $B$ of its marked working labels containing $A$. Thus at most $M$ distinct working labels are used while this hold persists. Upon a redraw it learns the new bits on $F\cup A$, then uses a bounded sequence of additional probes to choose the next hold. A flagged Bellman policy is enough, including when it omits some marked successes. No other bit of the virtual mask is consulted.

Extend $T$ to a basis of $T\cup B$. Write it as $T\cup D$ with $D\subseteq B\setminus T$. Then $|B\setminus D|\le k$ since this basis has size at least $|B|$. Use $A\cap D$ beside $T$ on opening and $D$ beside $T$ thereafter. Both losses are at most $k$. Keep $D$ fixed throughout this virtual hold. Select the covering matching afresh, omitting first hops into occupied queues. The **labels** in $T$ stay reserved, while the sources assigned to them may change. Fixing their original sources would invalidate this rank argument.

On an alarm the sender has already executed these projected opening actions. Learn all the required nonreserved virtual outcomes in $F\cup A$ by physical tests, one at a time as necessary, including those missed on opening. A virtually full label might actually have drained, so send to it when vacant. A physically full label always reveals its bit by retry. Use private bits in $T$. Continue with the virtual probes, then resume at an epoch boundary. A test on a newly blocked nonreserved exit leaves a resident, and that label now belongs to the virtual failed set as well. These observations all precede any later virtual decision that uses them. Virtual copy slots are simulated from known outcomes, without feeding actual disagreements back into the rule.

Here is the discrepancy accounting on stretches long enough for these initial tests. Call a nonreserved real resident **extra** if it is outside the virtual failed set. At each restart scan the same nonreserved labels for the physical and virtual systems, recording all failures in both. Use private outcomes inside $T$. Thus there are no extra nonreserved residents after the scan. At a new draw an old extra survives only when its exit is again blocked, with probability $1-s$. On an alarm, any formerly virtual failed label still blocked is tested in the virtual opening and remains virtual. Every real working-set label tested in the actual opening was in $A$, so any new real failure there is also virtual. During recovery only virtual tests outside $T$ are required. Hence alarms create no new extras. On a miss, at most $M$ new extras can appear over the entire stretch since all newly attempted nonreserved labels belong to $D$. Their bits need not be independent of the policy conditional on a miss. Only the size bound is used. Conditional on any fixed redraw dates the expected extra count therefore satisfies
$$
 e_{j+1}\le(1-s)e_j+M\delta,\qquad e_0=0 .
$$
Averaging over the lengths gives at most $M\delta/s$ excess failures per slot, plus at most $k$ from $T$. In a stretch following an alarm, service outside $T$ loses at most $k$ per settled slot because $B$ contains actual working labels there. Following a miss, charge at most $M$ per slot. The probability that the most recent draw was a miss is at most $\delta$. This proves (2).

For clarity on limits, run the ideal virtual chain using the true mask at each accepted alarm whether or not the physical receiver has completed its probes. The conditional accounting just given applies to this ideal construction with instantaneous tests. Initialize from a full scan and restart in chunks of $\lceil r^{-5/4}\rceil$ epochs as in the [return proof](multi-graph.md). There are $O(d+1)$ setup epochs per alarm or restart. The probability of any interruption in a chunk is $O_d(r+r^2\lceil r^{-5/4}\rceil)$ by counting pairs of close flags and flags in the initial scan. Use any legal fallback if observations become inconsistent. Charge the bounded payment range for the whole interrupted chunk, without conditioning the ideal recurrence on the absence of interruptions. Outside interruptions the physical and ideal settled states agree. For fixed $k$ the virtual clock still has a diverging expected draw count per complete chunk, so summing its tight rows gives $G^+$ up to vanishing error. Take a subsequence for the two pairs of rates. No uniform-in-graph horizon estimate is claimed.

## From the bound to a price at a delivery target

At a flagged point with $Y_v>k+M\delta$, (2) gives a queue price at most
$$
 2+\frac{F_v+k+M\delta/s}{Y_v-k-M\delta}
$$
through the lower rate $Y_v-k-M\delta$. This comparison explicitly allows rate loss. For the **same floor**, let $Y$ be full capacity and suppose $Y-\rho\ge\epsilon M$ for a fixed $\epsilon>0$. Write $a=k+M\delta$, $c=k+M\delta/s$. Let $F^\pm$ be the minimum failures at each rate. Since the regions are compact and convex and include silence, these lower boundaries are convex and nondecreasing. For $\rho>a$ the supporting lines and (1) give
$$
 F^-(\rho-a)=\sup_{\lambda\ge0}\{\lambda(\rho-a)-G^-(\lambda)\}
 \le F^+(\rho)+c .
$$
For $\rho\le a$ use silence. In either case set $w=\min(a,\rho)$. Starting at $\rho-w$, a coin with weight $w/(Y-\rho+w)$ on the queue capacity search restores $\rho$. Its failure cost is at most $(q/s)(Y+(Y-sM)/s)\le (q/s)(1+1/s)M$ by the [graph search bound](multi-cross.md), with $q=1-s$. If the projected rate overshoots, silence restores the rate without increasing failures. Consequently
$$
 0\le Q^-(\rho)-Q^+(\rho)\le
 \frac{c+a(q/s)(1+1/s)/\epsilon}{\rho},                         \tag{3}
$$
where $Q^\pm$ are the least attempts per delivery at the same positive floor. For $\rho\ge\eta M$ with fixed $\eta>0$ this is $O_{s,\epsilon,\eta}(\log M/M)$. The rate slack is essential to this proof. It makes no such claim at exact capacity.

## What the alarm calculation checks in Lean

[MultiAlarm.lean](../../lean/Sea/MultiAlarm.lean) uses positive integer
weights $U,D$ for live and blocked exits. Put $s=U/(U+D)$,
$W=(U+D)^k$, $A=\max(U,D)^k$ and $\delta=A/W$. The theorems are in
`Routing.MultiAlarm`. All finite rational means can use one common scale.

For $k>0$, let $m$ be the product weight of the previous observed word.
`heaviest` gives $m\le A<W$. On a change, raise an alarm on $W-A$
tickets out of $W-m$. On a match stay silent. For any fixed payoffs
$x,z$ on silence and alarm, `thinning` sums over all $2^k$ fresh words
and gives the mean
$$
 \frac{Ax+(W-A)z}{W}.
$$
The calculation holds for every old word with the outside bits fixed.
Repeated conditioning gives independent alarm decisions on true draws.
Only the alarm is passed to the virtual policy. The physical observed word
can be biased conditional on an alarm.

For each draw interval let $e_i$ bound the mean extra occupancy outside
the reserved labels. With at most $B$ new discrepancies on a miss and
survival probability at most $1-s$ for each old one, `entry` and
`survival` give
$$
 e_0=0,\qquad e_{i+1}\le(1-s)e_i+B\delta
 \quad\Longrightarrow\quad e_i\le B\delta/s .
$$
`average` permits arbitrary fixed interval lengths after conditioning on
redraw dates, including a shortened final interval.

The matching construction supplies the rate loss and failure bounds.
Given $Y_v\le y+K+M\delta$ and $f\le F_v+K+B\delta/s$, `support` bounds
the loss at slope $\lambda$ by $(\lambda+1)K+(\lambda M+B/s)\delta$.
`price` also compares attempts per delivery after clearing both delivery
denominators. Here $K=k$ for reserved labels and $K=0$ for external
observations. The Lean calculation assumes the queue and matching estimates.

For $M>0$, choose any positive integer $h$ with
$h\min(s,1-s)\ge\max(s,1-s)$. By Bernoulli's inequality, each block of
$h$ labels at least halves the miss probability. `threshold` gives
$M\delta\le1$ at $k=h(\lfloor\log_2 M\rfloor+1)$. With $B=M$,
`bounded` then limits the loss beyond the monitor charge to
$\lambda+1/s$. Internal monitors require $k\le M$. For fair bits,
`fair` verifies this for $h=1$ at every positive rank.

## Small exact checks

Run [multi_alarm.py](../../scripts/experiments/multi_alarm.py) with Python 3.
It uses rational arithmetic and prints JSON. The examples use slope
$\lambda=63/50$.

**Reassigning sources matters.** On neighborhoods $AB,A$, reserving $A$
on the first source prevents any send to $B$. Moving $A$ to the second
source preserves $B$. The script enumerates all 5,050 graphs on one to
three sources and one to four labels, including isolates. For each of
the 67 distinct families of matchable sets, extend a nonempty monitor
set $T$ to a basis of $T\cup A$ using a matchable working set $A$.
Keep the same projected labels throughout a stretch. For all 12,394
choices including a subset of $A$ to serve, the union with $T$ remains
matchable and the subset loses at most $|T|$ sends.

With just one source on $AB$, reserving $A$ every slot can prevent a
recovery probe of $B$. The 16 two-epoch mask paths verify that monitoring
$A$ on opening and probing $B$ in slot two reveals both bits.

**Physical and virtual observations differ.** For
$s=1/5,1/3,1/2,2/3,4/5$ and one through five monitors, the script sums
each of 310 old-word cases jointly with two fresh outside bits. With one
monitor at $s=1/3$, the physical bit is live with probability $2/3$
conditional on an alarm under the stationary mask law. An independent
private bit restores $1/3$.

For a packet replay use neighborhoods $AB,C$ and three slots. Test $C$
every slot. The virtual policy waits on $AB$ at opening, then uses $A$
if its private $C$ works and $B$ otherwise. At initialization or detection
the physical policy tests this target in slot two. In slot three it tests
the other label if that label held a virtual resident on entry, repeating
the target otherwise. This recovers the old virtual retries even when a
packet cleared physically on a missed draw. On silence, continue the old
virtual schedule, suppressing sends to full buffers. Every resident retries.

Weight the settled copy payments of four successive draw intervals by
$1,3,2,4$. At $s=1/2$ the virtual $(y,f)$ is $(5/6,2789/2560)$ and
the physical pair is $(91/120,545/512)$. Mean extra occupancy outside
$C$ is $159/1280$. The support loss is $139/2000$. The checks include
a discrepancy surviving a detected redraw and the terminal packet ledger
on each epoch.

**Two ways to reduce the gap.** At rank 1,024 and $s=1/2$, the bound
$(\lambda+1)k+(\lambda+1/s)M\delta$ gives $26.49$ at $k=11$ and its
minimum $25.86$ at $k=10$. At $s=1/3$ the corresponding choices are
$k=22$ and $16$, giving about $50.303$ and $42.801$.

On $n$ disjoint fair copies of $K_{2,3}$ at ten slots, compare two
predetermined opening outcomes in **every other** group using the
[two-test rule](../../anchors/multi.md). Exactly one of $4^{n-1}$
outside words reproduces the past. The script checks the five marginal
balance equations at $n=1,2,3,4,8,16$. With $z$ the probability of
three residents in a given group,
$$
 7z=4^{1-n}(1/4+z),\qquad
 \frac{131n}{500}-(\lambda y-f)
 =\frac{27n}{16000(7\cdot4^{n-1}-1)} .
$$
The gap to the flag bound drops from $1/8000$ at two groups to
$27/592000$ at three. This calculation uses marginal laws and allows
the groups' alarms to be dependent.

## Connected nodes

- Uses [An exact certificate for hidden changes on a matching graph](multi-graph.md)
- Uses [A joint advantage before one mean redraw interval on any matching graph](multi-cross.md)
- Uses [One spare on a graph](spare-circuits.md)
- Uses [The value of a third automatic retry on a shared clock](multi-twin.md)
- Enables [Can a retry on one route save attempts on a different route?](../../causeways/multi.md)
- Enables [How much can perfect change notifications save on an arbitrary graph?](return-flag.md)
- [Research index](../../INDEX.md)
