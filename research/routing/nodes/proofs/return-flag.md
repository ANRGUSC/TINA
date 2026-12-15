---
id: "proof-return-flag"
title: "How much can perfect change notifications save on an arbitrary graph?"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-16"
depends_on: ["proof-multi-graph", "proof-multi-alarm", "proof-multi-limit", "proof-spare-circuits", "proof-matching-queue", "sea-return-mass", "sea-return-probe", "sea-return-compare", "proof-return-frontier"]
enables: ["proof-return-spares", "oracle-return-audit", "causeway-return", "oracle-age-literature", "proof-age-mask", "sea-age-price"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/ReturnFlag.lean", "theorems": ["Routing.ReturnFlag.Batch.sum", "Routing.ReturnFlag.silent", "Routing.ReturnFlag.advance", "Routing.ReturnFlag.extend", "Routing.ReturnFlag.Mean.sum", "Routing.ReturnFlag.constant", "Routing.ReturnFlag.floor", "Routing.ReturnFlag.trigger", "Routing.ReturnFlag.separation"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/return_flag.py", "command": "python scripts/experiments/return_flag.py", "last_exit_code": 0}]}
extension_hooks: ["H79"]
---

# How much can perfect change notifications save on an arbitrary graph?

An oracle tells a sender **after the first slot of each epoch** whether all the interference bits have just been redrawn. The oracle never names a working exit. On any fixed finite source–relay graph with independent bits on each redraw, the price advantage of this information is at most **$1/(s_*\rho)$ attempts per delivery** at a required rate $\rho$. Here $s_*$ is the smallest live probability. **At maximum delivery the advantage is zero.** This holds for unequal live probabilities too.

The first bound also works for any downward-closed family of simultaneous first hops, with unit buffers per relay and only aggregate service counted. The exact high-reward and capacity claims use the extension property of [matchable relay sets](spare-circuits.md). The earlier [monitor construction](multi-alarm.md) gave a logarithm in the numerator and required slack below capacity. This proof spends no slots on reserved monitors.

## Scope and statements

Use the [matching queues](matching-queue.md). Every source has an offer each slot. Match some sources to vacant unit buffers, then let all residents, including new admissions, attempt their exits. A failure stays and retries automatically. Start empty and count one final successful exit per remaining resident. Changing the matching is free. Idling is allowed. Skip sends to full relays since rejections convey no extra information. The sender can use every pre-offer queue observation, remember its actions and randomize. In the more general menu, specify which sets of vacant relays can simultaneously receive a packet, assume every subset is feasible too and remove unusable labels.

There are $E$ epochs of $b\ge2$ slots. An initial draw fixes all exit states. Each later epoch independently redraws all exits with probability $r$ and otherwise keeps them fixed. A fresh draw gives independent live bits with $0<s_i<1$, $q_i=1-s_i$. Take $r\to0$, $Er\to\infty$ at fixed graph, probabilities and $b$. All claims below concern these limiting regions. Let $y$ be expected deliveries and $f$ expected failed exits per slot. Price is the ratio of expected attempts to expected deliveries, $2+f/y$.

Use $+$ for the notified sender and $-$ for queues alone. Let $G^\pm(\lambda)$ maximize $\lambda y-f$ for $\lambda\ge0$. Write $P^\pm(\rho)$ for the minimum price at a positive limiting delivery floor. Let $R(S)$ be the maximum feasible size inside $S$, $M$ the overall maximum, and $Y=\mathbb E R(X)$ the capacity on a fresh live set $X$. A periodic full scan followed by service of a best working set attains $Y$ in the limit. Set
$$
 s_*=\min_i s_i,\qquad q_*=\min_i q_i,\qquad
 c_i=q_i/s_i,\qquad c=\max_i c_i=(1-s_*)/s_*.
$$

**Information bound.** For any downward-closed menu let $k=\lceil G^+(\lambda)/(\lambda+c)\rceil$. Then
$$
 \boxed{0\le G^+(\lambda)-G^-(\lambda)
 \le \min\{1/s_*,\,cM(1-s_*q_*)^k\}.}                       \tag{1}
$$
At every $0<\rho\le Y$,
$$
 \boxed{0\le P^-(\rho)-P^+(\rho)\le \frac1{s_*\rho}.}        \tag{2}
$$
In particular, at a floor proportional to $M$ the price gap is $O(1/M)$ for success probabilities bounded away from zero. At any fixed $\lambda>c$, a permanent maximum set gives $G^+\ge M(s_*\lambda-(1-s_*))$. Thus the second bound in (1) is exponentially small in $M$ when the probabilities stay in a fixed interval inside $(0,1)$ with a fixed positive margin in $\lambda-c$. These are sequential limits. There is no uniform finite-run guarantee as the graph grows.

**Exact part of the curve.** For matching graphs and, more generally, any matroid of feasible sets,
$$
 G^-(\lambda)=G^+(\lambda)\quad\text{whenever }\lambda\ge bc.
 \tag{3}
$$
At every $\lambda>c\max\{b,1+1/s_*\}$ an optimum attains $Y$. The minimum price there is common to both senders and independent of $b$. A finite linear program suffices to compute it. The price curves also coincide from the right derivative of $G^+$ at $bc$ through $Y$. That interval can consist of the endpoint alone. For common $s$ the [basic price](matching-queue.md) $2+q/s$ is already exact through $sM$.

The [unannounced labelled calculation](multi-graph.md) follows the actual copy schedule until a disagreement, then may use true marks. Its score lies between $G^-$ and $G^+$. The same error bounds therefore apply to it, and it is exact throughout the regions just proved. None of these assertions requires the unannounced calculation to be exact at intermediate slopes.

## The policy behind the bounds

Take a [notified Bellman solution](multi-graph.md) with a tight action at every state, gain $g=G^+(\lambda)$ and bias $V$ normalized to zero at empty marks. The state $(F,L)$ contains the failed and live labels tested since a true redraw. A tight action gives equality in its Bellman inequality. Existence follows from finite discounted problems by the communication argument there. The same proof works for a downward-closed menu because the empty action and all individual labels are available. It uses no exchange property.

A probe tests one more label under its conditional law. A hold is the schedule used when nothing changes. In a notified hold, write $A$ for the first-slot working set and use a fixed largest feasible $B\subseteq L$ in every subsequent slot. Nothing after the opening affects the fresh continuation when a flag is supplied. Write $D=B\setminus A$. With $W(S)$ the mean of $V$ after testing $S$ on a fresh draw, tightness is
$$
 g+V(F,L)=\frac{\lambda}{b}(|A|+(b-1)|B|)-|F|+W(F\cup A).
$$
Use any fixed tie rule. Two facts let a queue-only sender carry out this table.

1. By the [probe estimate](../sea/return-probe.md), a compulsory new test of $i$ lowers expected $V$ by between zero and $c_i$. The estimate holds after every pattern of other outcomes.
2. By [comparison with a failed or working mark](../sea/return-compare.md), the same hold stays tight at $(F,A\cup B)$ after dropping every unused working mark. Also $V(F,L)\ge-(\lambda+1/s_*)|F|$.

Execute that schedule each epoch. If the opener differs from the expected outcomes, use all its outcomes as new marks and follow notified tight probes to the next hold. If it agrees, perform the second slot including **every** test in $D$. On a disagreement now use all observed outcomes since the start of this epoch to resume tight probes. If it still agrees, keep the very same hold. A hidden change in this last case has left true marks $(F,A\cup B)$. By fact 2 the selected hold is still tight. All later slots repeat known results. There is no need to identify the date of that hidden change.

On a redraw starting in this hold the only extra loss of continuation is from the compulsory tests in $D$. They occur with probability $\prod_{i\in F}q_i\prod_{i\in A}s_i$. A simultaneous batch can be exposed in any fixed internal order to sum the one-test bounds. Thus the conditional expected loss $d(F,L)$ satisfies
$$
 0\le d(F,L)\le \prod_{i\in F}q_i\prod_{i\in A}s_i\sum_{i\in D}c_i
 \le z^{|F|}\min\left\{\sum_{i\in L}c_i,cM\right\},
 \qquad z=1-s_* .                                          \tag{4}
$$
This statement conditions on the state before a redraw. A bound averaged under the notified policy alone would be insufficient.

## Averaging under the policy actually played

In the ideal process resolve probes instantaneously at each draw. Given the preceding settled history, the next hold is the leaf of an adaptive tree on a fresh mask. Its tests include all entering residents. On a silent branch use the trimmed marks even if the physical sender remembers more. Every genuinely untested bit retains its independent fresh law. In particular no choice in that tree looked at an unexposed outcome.

At counts and sets $F,L$ define
$$
 W_0=z^{|F|}\left(\frac1{s_*}+\sum_{i\in L}c_i\right).
$$
When an untested $i$ is exposed, the conditional expected change, divided by $z^{|F|}$, is
$$
 s_i c_i-q_i s_*\left(\frac1{s_*}+\sum_{j\in L}c_j\right)
 =-q_i s_*\sum_{j\in L}c_j\le0.
$$
Stopping at any leaf therefore gives $\mathbb E W_0\le1/s_*$. Together with (4) this proves the constant bound per draw, including when many groups use their routine retries to detect the same change.

For the second bound, $W(S)\le0$ for every $S$ by the probe inequalities at empty marks. Every tight hold therefore obeys
$$
 -(\lambda+1/s_*)|F|\le V(F,L)\le\lambda|L|-|F|-g .
$$
It has at least $k$ marked labels. For each of the first $k$ tests the expected multiplier on $z^{|F|}$ is $1-s_*q_i\le1-s_*q_*$. Later tests only reduce this variable. Applying (4) proves the exponential bound. The [stopping calculation](../sea/return-mass.md) gives the common-probability proof in integer units.

To see why the per-draw bounds give (1), keep the actual chosen hold in the ideal state and let $R$ be its copy score per slot. The expected increment of $V/r$ in an ordinary epoch conditional on the previous history is $g-R-d(F,L)$. All optional tests after the required batches are tight. The expected loss is bounded by (1) at every post-draw hold, even conditional on preceding draw dates. Copy durations are independent of the tests. Summing over epochs cancels potential changes. One can scan all labels on startup and restart in chunks of $\lceil r^{-3/2}\rceil$ epochs. The expected endpoint cost per epoch is $O(1/(Er)+\sqrt r)$. For the initial state of each chunk a full scan itself is an adaptive tree, followed by a tight hold.

In the physical queues the initial scan and each response take at most $O(d+1)$ epochs for $d$ labels. Send one probe per slot when needed, let every resident retry, and restart a hold on an epoch boundary. Charge the full bounded range on any chunk with a change during its scan or two changes within the response time. Its probability is $O_d(r+r^2\lceil r^{-3/2}\rceil)$. Use any legal fallback on inconsistent observations. In the remaining chunks, the physical settled states and the ideal table agree except during scans, fresh epochs and responses, a vanishing fraction. This is the [return construction](multi-graph.md) with no periodic rechecks. The loss calculation was unconditional on the ideal trees, so the exclusion of interrupted chunks does not change the tested-bit law.

## Prices and the exact upper end

Let $F^\pm(y)$ be minimum failures at rate $y$. These convex lower boundaries include silence. Their quotients by $y$ are nondecreasing, so the minimum price at a positive floor is $2+F^\pm(\rho)/\rho$. By the [compact limit](multi-limit.md) and the notified occupation polygon,
$$
 F^\pm(y)=\sup_{\lambda\ge0}\{\lambda y-G^\pm(\lambda)\}.
$$
This holds at the right endpoint too by lower semicontinuity and an interior limit. The limit proof extends to downward-closed menus because its physical replay only deletes sends and schedules individual tests. Subtracting the bounds gives (2), including capacity.

For a sharper price estimate set $p=P^+(\rho)-2\ge c$ in the common-$s$ case. Any supporting slope of $F^-$ at an interior $\rho$ is at least $p$ by convexity from the origin. At such a slope $\lambda$, $F^--F^+\le G^+-G^-$. The function $(s\lambda-q)/(\lambda+c)$ increases with $\lambda$. Consequently the bound $1/s$ in (2)'s numerator can be replaced by the minimum of that constant and
$$
 cM(1-sq)^{\left\lceil M(sp-q)/(p+c)\right\rceil}.
$$

Now assume matroid exchange. Extend $A$ to a basis $B$ of $L$. This is a permissible choice of the largest second-slot set. Moving all $|D|$ delayed labels into the opener gains $\lambda |D|/b$ on a copy and costs at most $c|D|$ in fresh continuation. If $\lambda\ge bc$ the full opening is tight too. Repeating it has no second batch. Its silence is safe by the same trimming argument. This proves (3). Equality of supports on this half-line gives equality of the price curves at all exposed rates there and their interpolations. More precisely, the common support has the same one-sided derivatives at every interior slope on the half-line. These are the extreme rates of the maximizing face. Include the right derivative at $bc$ by a limit from above.

Finally suppose a full-opening tight hold at $B$ could still enlarge rank by an unmarked $i$. Probe $i$ instead. If it works, add it to $B$ in all slots. If it fails, let it retry and serve $B$ unchanged. Both branches add exactly the same single test to the next fresh opener. Relative to holding immediately the improvement is at least
$$
 s_i\lambda-q_i-c_i>0\qquad
 \text{for }\lambda>c(1+1/s_*).
$$
This contradicts tightness. Thus $B$ spans every untested label and all known live labels. For every possible completion it has exactly the true live rank. Its rate is $Y$. The menu of such full holds and intervening probes, their transition laws and their costs are independent of $b$. A policy attaining $Y$ in this menu at one epoch length has identical limiting rates at every other fixed length. Since each length has an optimal capacity policy in this same menu, the minimum price at $Y$ is independent of $b$.

## Reproduce and check

[return_flag.py](../../scripts/experiments/return_flag.py) solves the notified program with common $s$, using the [labelled calculator](return-frontier.md) for finite policy evaluation. It independently checks every opener, probe loss, full-basis completion and monotonicity inequality. It then runs the same chosen rules without announcements, checking the resulting score against each closed class of the resulting transition matrix. This gives a guaranteed interval even if the hidden labelled optimum itself has no certified return. An interval can collapse by comparison with the chord from the fixed matching to the capacity point. The executable cases have rational data and small graphs.

```sh
python scripts/experiments/return_flag.py --graph 7 7 --slots 10 --slope 63/50 --floor 5/4
python scripts/experiments/return_flag.py --graph 3 12 21 --slots 18 --floor 71/32
```

[ReturnFlag.lean](../../lean/Sea/ReturnFlag.lean) checks the cumulative test charge, its restriction to the silent branch, the two improvements of a hold, the conversion of a mean charge to the constant and the fixed-floor arithmetic. [ReturnProbe](../../lean/Sea/ReturnProbe.lean), [ReturnCompare](../../lean/Sea/ReturnCompare.lean) and [ReturnMass](../../lean/Sea/ReturnMass.lean) check the finite component inequalities. The heterogeneous stopping calculation, realization on physical queues, optimization and limiting arguments are written proofs.

## Connected nodes

- Uses [An exact certificate for hidden changes on a matching graph](multi-graph.md)
- Uses [How much can a whole graph gain from being told that interference changed?](multi-alarm.md)
- Uses [A convergent finite optimization for arbitrary queue histories](multi-limit.md)
- Uses [One spare on a graph](spare-circuits.md)
- Uses [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Uses [How many working marks survive a fresh draw?](../sea/return-mass.md)
- Uses [The loss from forcing a single probe](../sea/return-probe.md)
- Uses [Comparing a failed mark, no mark and a working mark](../sea/return-compare.md)
- Uses [When a fifth relay first lowers the price on an asymmetric graph](return-frontier.md)
- Enables [Exact hidden prices with few extra relays](return-spares.md)
- Enables [Independent replay of the queue price and report-age results](../oracles/return-audit.md)
- Enables [Can an unchanged queue hide a reason to switch relays?](../../causeways/return.md)
- Enables [Which parts of the age and feedback results follow from prior work?](../oracles/age-literature.md)
- Enables [What a live mask saves over queues](age-mask.md)
- Enables [What the failure counts imply about price](../sea/age-price.md)
- [Research index](../../INDEX.md)
