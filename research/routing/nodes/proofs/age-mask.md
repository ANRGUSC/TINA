---
id: "proof-age-mask"
title: "What a live mask saves over queues"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["sea-age-price", "proof-return-flag", "proof-return-gap", "proof-matching-queue", "proof-age-series"]
enables: ["friction-age-mask", "oracle-age-robust", "oracle-age-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_mask.py", "command": "python scripts/experiments/age_mask.py", "last_exit_code": 0}]}
extension_hooks: []
---

# What a live mask saves over queues

**Target 2, stage 2a.** A sender that sees the whole mask before choosing pays exactly the route length. Queue observations can cost a constant extra amount **per delivery** even at high rank. The [proposed inverse-rate bound fails](../friction/age-mask.md). For independent routes on a matroid the premium at every feasible floor is at most $(1-s_*)/s_*^2$. Here $s_*$ is the smallest probability that an entire route works. The bound extends to dependent routes with a conditional probability in the second factor. A separate exact formula at capacity covers correlated two-hop partition matroids with symmetry within each part.

The [notification bound](return-flag.md) concerns a different observation. An announcement after the opening identifies the date of a change and leaves the untested outcomes unknown. All comparisons here give the informed sender every outcome **before** the first slot.

## Model and guarantees

Use the [matching queues](matching-queue.md) with a nonempty deletion-closed menu $\mathcal I$ of simultaneous first hops. Remove unusable labels. There are $d$ remaining routes, saturated offers, free changes, voluntary idling, pre-offer occupancy observations at all buffers and private coins. First hops are reliable. Each route has the same length $h\ge2$, private unit buffers and no downstream interference. In the [forward sweep](age-series.md) each occupied buffer tries its outgoing link once, in source-to-sink order including new arrivals. Failure or a full receiver costs one attempt and retains the packet. Finish by draining every packet successfully along its remaining links. A rejected first hop can be skipped and simulated. Each delivery costs $h$ successes and all failed attempts are extra.

The initial joint mask and every independent fresh mask have law $\mu$. At each later epoch copy or redraw with independent redraw probability $r$. Keep $b\ge2$ slots per epoch fixed, let $r\to0$ and $Er\to\infty$ for $E$ epochs. Prices are ratios of expectations. Write $y,f$ for expected deliveries and failures per slot. A positive floor $\rho$ allows vanishing shortfall. For upper bounds we give policies with limiting inferior rate at least $\rho$ and bound their limiting superior price. Lower bounds apply along every convergent subsequence.

Let $X$ contain the routes whose downstream links all work, $s_i=\Pr(i\in X)$, $q_i=1-s_i$, $s_*=\min_i s_i>0$, $q=1-s_*$. Write $R(U)$ for the largest feasible size inside $U$, $M=R([d])$ and $Y=\mathbb E R(X)>0$. Let $t$ be the smallest conditional chance a route works given any positive-mass pattern of the other **route indicators**. One may condition on all the others since a coarser probability is an average. Full support on route indicators suffices for $t>0$.

Both senders have capacity $Y$. For $0<\rho\le Y$ write $\Delta(\rho)$ for the infimal queue price less the informed price $h$. For **any** menu and joint law the finite calculation below gives a failure bound $\bar f$. For a matroid with $t>0$ it gives the additional bound

$$
 0\le\Delta(\rho)\le\frac{\bar f}{Y}\le\frac{\sum_i q_i}{Y},
 \qquad
 \boxed{\quad\frac{\bar f}{Y}\le\frac{q}{s_* t}
                 \quad\text{on matroids.}\quad}                  \tag{1}
$$

If fresh route indicators are independent, $t=s_*$. In particular the bound for $h$-hop routes with independent links of reliability at least $u$ is $(1-u^{h-1})/u^{2(h-1)}$. Take the network and all probabilities fixed before taking the limits.

A constant mask admits at most $h-1$ packets per blocked route over the whole stretch. Admitted packets cannot cross a permanently closed link and its upstream buffers have bounded space. Thus with $H=bE$,

$$
 y\le Y + d(h-1)(1+(E-1)r)/H .
$$

The informed sender selects a maximum subset of $X$ each slot. Every packet clears immediately and price is $h$ even at finite horizon. For the queue upper bound it suffices to serve at capacity. Mixing with silence at startup can reduce the rate without changing the ratio.

## A finite calculation for a queue policy

Keep at most one packet on each route. An admission to an empty route clears within the slot exactly when the route works. Otherwise the first dead link retains one packet, making one failed attempt every slot on a constant mask. A resident from an earlier draw might clear **only the suffix**. In that case test the empty route from its start before using its success as evidence about the entire route.

Use pairs $(F,A)$ with one resident on each route in $F$, none elsewhere, and $A$ a maximum feasible subset of $[d]\setminus F$. In a settled pair the residents are blocked and $A$ works. Each round sends to $A$ and observes retries. Recheck every cleared old resident's route separately, with no other new admissions in those recheck slots. For two hops its exit success already proves the route works. With the mask frozen, the new resident set and the observed live set are

$$
 F'=(F\cup A)\setminus X,\qquad L=(F\cup A)\cap X .
$$

Choose a maximum feasible $A'$ outside $F'$, breaking ties by maximizing first $|A'\cap A\cap X|$ and then $|A'\cap L|$, with a fixed order last. Both comparisons use only observations. Start empty with any maximum action. On inconsistent observations during rechecks end the round with the actual residents and any maximum action outside them. Each round lasts at most $d+1$ slots.

After a first complete round on a fixed mask all residents are blocked. Each further round either adds a resident or repeats a working maximum action forever. Indeed, when $A$ works and $F$ stays blocked the tie rule retains $A$. Thus even from an interrupted round a fixed mask settles in a bounded number of slots. At settlement $X\subseteq[d]\setminus F$ and $A\subseteq X$, so $|A|=R(X)$. Silence requires no inference about a redraw date.

For each starting pair and each fresh $X$, iterate the displayed rule to settlement. Let $K$ be this finite transition matrix, averaged over the law of $X$. Set

$$
 \bar f=\max_{\pi K=\pi}\mathbb E_{\pi}|F|
$$

over probability vectors. A positive mass on the all-dead mask makes this invariant law unique because all rows put at least that mass at $([d],\varnothing)$. For each invariant law $\mathbb E_{\pi}|A|=Y$ and $\mathbb E_{\pi}|F|\le\sum_i q_i$ by looking at the end of one transition.

Here is why this calculation bounds physical prices. At the end of epoch $j$ let $Z_j$ be the pair the controller would settle on if the mask stayed fixed. On a copy $Z_j=Z_{j-1}$, even if the physical controller is still testing. On a redraw from a physically settled epoch the new conditional law is $K(Z_{j-1},\cdot)$. A previous epoch can be unsettled only near startup or within a bounded number of epochs of a redraw. Its mean probability over the run is $O_d(r+1/E)$. The next flag is independent of that event. Summing the expected changes of each state indicator and dividing by $Er$ therefore gives

$$
 \|\nu K-\nu\|_1=O_d(r+1/(Er)),\qquad
 \nu=E^{-1}\sum_{j=1}^{E}\mathcal L(Z_j).
$$

The same bounded response windows cost $O_{d,h}(r+1/E)$ in average rates and failures. Outside them the per-slot counts are $|A|,|F|$. Admissions equal deliveries including recovery. Every subsequential limit of $\nu$ is invariant, proving the first bound in (1).

## Why the matroid bound needs only two probabilities

Take any invariant law and put $f=\mathbb E|F|$. The fresh opening exposes $F\cup A$. The expected number failing there is at most $q(f+Y)$ by the **marginal** probabilities and independence of the new mask from the old pair. Write $k,z$ for expected additional distinct live and failed tests in the transition. Count full-route tests of cleared suffixes as part of the opening.

Matroid extension lets the next maximum action contain $A\cap X$ and a basis of all live opening outcomes extending that set. Later actions retain every successful member of the previous action and extend it with untested routes. Indeed retained successes span the live outcomes already discarded. A basis of the remaining ground set containing those successes cannot include another element they span. Thus all later new successes contribute a unit of rank, including when several are tested together. No additional dead label is retested as a new one. Consequently

$$
 k=\mathbb E[R(X)-R((F\cup A)\cap X)]\le Y-s_*Y=qY .
$$

Outside the opening the choice to test uses only previously revealed route bits. The rule uses no internal link information in choosing labels, even when the location of a blockage is visible. Within a simultaneous batch expose the outcomes in a fixed order. Every new label then works with conditional probability at least $t$. This gives

$$
 t z\le(1-t)k,\qquad f\le q(f+Y)+z,\qquad
 s_* t f\le qY .
$$

This proves (1). A sharper floor-dependent upper bound follows by taking the lower convex envelope in **rate and failures** of $(0,0)$, $(Y,\bar f)$ and the points $(\sum_{i\in B}s_i,\sum_{i\in B}q_i)$ for feasible $B$. Run the one-packet rule only on $B$, sending whenever vacant. Each live route contributes one delivery and each blocked route one failure after bounded transients. Divide the resulting failure bound at $\rho$ by $\rho$.

## Independent routes give an exact low-rate segment

For this converse assume the internal masks of distinct routes are independent on each draw. Dependence among links of the same route is allowed. For any queue policy let $y_i$ be limiting admissions and $f_i$ limiting failed attempts on route $i$. Then

$$
 0\le y_i\le s_i,\qquad f_i\ge(q_i/s_i)y_i.                 \tag{2}
$$

Fix the current draw date, earlier history, coins and all other routes' masks. Compare the current stretch with the hypothetical path where route $i$ is entirely live. Suppose that path admits to $i$ in the slot being scored. Under every blocked alternative it incurs at least one failure on $i$ in that slot. If the histories first diverged earlier, some packet had a successful move in the live case and hit a closed link in the other. It remains there retrying. With no earlier divergence the same admission is made. The forward sweep takes it through successive links until a closed link or full receiver causes a failure. This argument allows multiple residents and arbitrary cross-route coordination. Averaging charges $q_i/s_i$ times the probability of a live admission. The finite blocked-admission allowance above vanishes, proving (2).

With common $s_i=s$, every menu therefore has $\Delta(\rho)=(1-s)/s$ through $\rho=sM$, attained on a fixed maximum set. For the free matroid (all subsets feasible) and unequal probabilities, sort the routes by decreasing $s_i$. Fill the floor using amounts $x_i$ in that order, up to $s_i$ each. Then

$$
 \Delta(\rho)=\rho^{-1}\sum_i(q_i/s_i)x_i .
$$

Inequality (2) gives the minimizing linear program. Any solution above the floor can be scaled to the floor at unchanged price. Initial random activation of routes with probabilities $x_i/s_i$ attains the stated rates. The [rank obstruction](../friction/age-mask.md) follows already on this free matroid.

## Exact capacity prices for symmetric quota groups

Return to **two hops**. Partition the labels into groups with a separate positive quota in each group. Assume full support and invariance of the fresh law under permutations within each group, leaving every other label fixed. Arbitrary dependence of live counts across groups is allowed.

In a group of size $n$ and quota $m\le n$, let $a$ count residents just before a draw. Read its fresh bits in a fixed order $\omega$. Let $T_m$ be the position of the $m$-th one, using $n$ if there are fewer. Define $D(a,\omega)$ as the number of zeros through position

$$
 \max\{\min(n,a+m),T_m\}.
$$

Let $K_g$ be the transition law of $D(a,\omega)$ and $\pi_g$ its unique invariant distribution. Then

$$
 \boxed{\displaystyle
 \Delta(Y)=Y^{-1}\sum_g\sum_{a=0}^{n_g}a\,\pi_g(a).}        \tag{3}
$$

The group rule opens with all residents and as many new sends as possible. Retain known working labels up to the quota. Fill spare positions from untested labels until the quota works or all labels have been tried. This is the maximal-service construction above with priority within each group. In particular it needs no redraw signal. Beyond the compulsory batch each further batch is at most the remaining shortage, so a quota reached in such a batch is first reached on its last test. The new failed count has kernel $K_g$. Conditional on the other groups’ fresh masks, adaptive exposure has the same law as a fixed order under that conditioning. Averaging over those masks gives $K_g$. The all-dead event gives a common reset in every row. This proves attainment.

### Why arbitrary histories cannot improve (3)

A capacity sequence has vanishing mean shortfall of live admissions from live rank. This holds also separately at each position of the fixed-length epoch, since deficits are nonnegative and blocked admissions vanish. Consider the sets of distinct labels tested since the most recent true draw. Every tested dead label is resident and every resident at an epoch end is such a label.

Two exceptional events have vanishing probabilities averaged over epochs.

1. At epoch end a group has seen fewer than $m$ distinct live labels and still has an untested label.
2. Given $a$ residents at epoch end, the next opening would admit fewer than $\min(m,n-a)$ in that group on a copy.

For the first event complete every untested label to live. No observed outcome changes and the last slot's live admissions fall short of the completed rank. For the second use the same completion through the epoch end. On the next copy the whole complement of the residents works and the opener is chosen before any fresh observation. Its live deficit is at least one. To justify these changes of mask, fix the draw dates through the current epoch, the earlier history and the private tape. Each bad case gives a completed draw of probability at least $\min_x\mu(x)>0$ and identical observations through that end. Thus its conditional probability is bounded by the corresponding conditional expected deficit divided by this minimum, with another factor $1/(1-r)$ for the following copy. The initial and last unmatched epochs have negligible weight. The second event depends on no next flag, hence also controls the opening at a redraw.

Write $a_j$ for the end count and $\sigma_j$ for the last draw epoch through $j$. Ignore the initial stretch at mean cost at most $1/(Er)$ in probabilities. At draw $\sigma_j$ all residents retry. Except for event 2 at the preceding end, the first batch has $\min(n,a_{\sigma_j-1}+m)$ tests. Until epoch $j$, list each distinct test in order, breaking ties deterministically, then append untested labels in a fixed order. Conditional on the old history and the draw dates the resulting bits have the fresh exchangeable law. This follows by revealing the other groups' masks first and then exposing one chosen group label at a time. Every unobserved label is symmetric given that history. Except for event 1 at $j$, at least $T_m$ positions have been exposed. Thus

$$
 a_j\ge D(a_{\sigma_j-1},\omega).
$$

The exception at a last draw stays negligible under this sampling. For any bounded past statistic $u_{k-1}$ its expected contribution at a uniformly selected epoch from $\sigma_j=k\ge2$ is weighted by
$E^{-1}\sum_{j=k}^E r(1-r)^{j-k}=E^{-1}(1-(1-r)^{E-k+1})$.
The total discrepancy from uniform weights is $O(1/(Er))$. This applies to event 2 and to each possible preceding count.

Consequently every limit $\eta$ of the time-averaged end-count laws stochastically dominates $\eta K_g$, meaning each upper-tail probability is at least as large. The function $D(a,\omega)$ is nondecreasing in $a$, so iteration gives dominance over $\eta K_g^j$ for every $j$. The common reset gives convergence to $\pi_g$. Finally on copies every previous end resident fails in every slot. Mean failures are therefore at least $1-r$ times the preceding mean end count up to boundary terms. Sum the group inequalities and take limits to prove (3).

## Three correlated relays

For the [three-relay law](return-gap.md), all eight masks have mass $1/32$ except the three pairs of mass $9/32$. The groups are $AB,C$, each with quota one. For $AB$ the rows indexed by $0,1,2$ residents are $(10,5,1)/16$, $(5,10,1)/16$, $(5,10,1)/16$. Thus any limiting end law in the converse has empty probability $p$ with $16p\le10p+5(1-p)$ and full probability at least $1/16$. This gives $11p\le5$ and

$$
 f\ge1-p+1/16+3/8\ge173/176.
$$

The invariant pair probabilities are $(80,85,11)/176$. Including $C$ gives $Y=25/16$, so the exact premium at capacity is **$173/275$ for every fixed $b\ge2$**. This also bounds every lower floor, improving on the all-resident bound $18/25$. At ten slots the earlier interior point $(783/512,213/256)$ further improves the upper bound at some lower floors. Formula (3) concerns the capacity endpoint only.

## Exact checks

Run the [rational replay](../../scripts/experiments/age_mask.py) with Python 3. It prints JSON. It solves the full pair-state balance equations and independently the quota-count equations. Both give $173/176$ in the three-relay case and $1377/728$ on the fair uniform rank-two matroid on four labels. The script also checks a heterogeneous product law, the conflict star, two obstruction families and 642 frozen suffix tests. These finite checks illustrate the calculations. The coupling, limiting bounds and stochastic comparison above are written arguments.

## Connected nodes

- Uses [What the failure counts imply about price](../sea/age-price.md)
- Uses [How much can perfect change notifications save on an arbitrary graph?](return-flag.md)
- Uses [A strict gap after a silent redraw on three correlated relays](return-gap.md)
- Uses [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Uses [When do link ages combine along a route?](age-series.md)
- Enables [A live mask saves at most a constant divided by the delivery floor](../friction/age-mask.md)
- Enables [Which comparisons survive paid signalling, receipts and short runs?](../oracles/age-robust.md)
- Enables [What was checked in the age and feedback cycle](../oracles/age-audit.md)
- [Research index](../../INDEX.md)
