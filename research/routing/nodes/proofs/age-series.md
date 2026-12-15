---
id: "proof-age-series"
title: "When do link ages combine along a route?"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 1
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-age-payoff", "proof-matching-queue", "proof-age-structure"]
enables: ["friction-age-product", "proof-age-many", "proof-age-refresh", "proof-age-mask", "oracle-age-robust", "proof-age-receipt", "proof-tree-ack", "proof-tree-clk"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_series.py", "command": "python scripts/experiments/age_series.py", "last_exit_code": 0}]}
extension_hooks: []
---

# When do link ages combine along a route?

**A common redraw can correlate the link posteriors even when all bits in a fresh draw are independent.** A different issue arises at the sender. With two parallel two-link routes and four fair bits, a pre-slot queue observer gets exactly $25/72$ deliveries per slot under common redraws. A sender with admission acknowledgements as well gets $7/16$. If the first hop is reliable and the two random links follow it, queues alone get $7/16$.

## Service and information

Use the [matching queue](matching-queue.md) timing. There are $E$ epochs of $b\ge2$ slots. A saturated sender chooses one route or idles, with free changes. More generally it may select a set from a fixed menu of simultaneously usable routes with enough offers for every selection. Each selected route gets one entry attempt per slot. Routes initially have disjoint interiors and a unit buffer at each internal vertex. Every admitted packet stays on its route.

Sweep from source to sink once per slot. A transfer requires a live edge and space at the receiver. A failed or blocked entry admits nothing. Every occupied relay attempts its next edge once, even if blocked and even if the source is idle or serving another route. A failed or blocked internal attempt leaves the packet at the sending relay. Newly received packets can continue in the same slot. Start empty and count a successful final drain, so deliveries equal admissions in aggregate. A failed probe counts as an attempt. Here we optimize expected deliveries per traffic slot, without a price constraint.

The stationary link bits on a fresh draw are independent with probabilities $s_i$ in $(0,1)$. Reliable hops can be added separately. The main clock copies the entire mask or redraws it with probability $r$ at each epoch boundary, independently of the past. We also consider a separate such clock per link. Take $r\to0$, $Er\to\infty$ at fixed graph and $b$.

* A held sender repeats its choice throughout the epoch. It has the full stationary history of reports through date $n-a_i$ on each link $i$ in epoch $n$, its past commands and private coins. It gets no service feedback. Write $z_i=\exp(-\lim r a_i)$ for positive integer delays.
* A queue sender can change its choice each slot using all pre-slot relay occupancies and past choices, with independent coins. By default no entry or delivery acknowledgment, mid-slot queue, report or reset flag is given.
* The live benchmark knows the current mask. Giving an acknowledgment to either of the first two senders will be an explicit change.

## Reduction to whole routes

Let $m_P$ be the number of relay buffers of route $P$ and $D=\sum_P m_P$. On **any** stretch of constant bits, the admissions to $P$ differ from the number of its selections times $\prod_{i\in P} X_i$ by at most $m_P$, for any initial occupancies and even for adaptive switches. Here $X_i$ is the current live bit, with reliable hops set to one.

If an edge fails, all new admissions are trapped before the first such edge, where at most $m_P$ packets fit. If all edges work, the last buffer is empty after one sweep. After two sweeps the last two are empty, and so on by induction. Every subsequent entry succeeds. This also handles a route with no buffer. If $h$ bounds the probability of some redraw at a boundary, the expected rate error is at most

$$
 \varepsilon=\frac{D}{b}\big(E^{-1}+(1-E^{-1})h\big).
$$

Take $h=r$ on the main clock or $1-(1-r)^d$ on $d$ independent clocks. Without terminal drain add $D/(bE)$. A bufferless transmission requiring every edge in the slot gives the product exactly, with zero error.

For report history $\mathcal H$ put $p_P=\Pr(X_i=1\text{ for all } i\in P\mid\mathcal H)$. If $\mathcal A$ is the entry menu, the held and live capacities are

$$
 H=\lim\mathbb E\max_{A\in\mathcal A}\sum_{P\in A} p_P,
 \qquad
 Y=\mathbb E\max_{A\in\mathcal A}\sum_{P\in A}\prod_{i\in P}X_i.
$$

At finite parameters the respective expressions before taking limits are within $\varepsilon$ of optimal. Indeed, history and commands supply no service evidence, and actions do not affect future reports. Maximizing each epoch's conditional opportunity therefore works. The bound above controls the error uniformly over all policies. For a single path, **held, queue and live** all have limiting capacity $\prod_i s_i$ for any ages. This gives $1/4$ for two fair random links with one relay or with a reliable entrance and two relays, and $1/8$ for three random fair links with two relays.

### Single path at fixed redraw probability

Always attempting entry is optimal even at a finite horizon. Couple two schedules using the same masks. Each live internal update on adjacent occupancies is $(x,y)\mapsto(xy,x\vee y)$, increasing in both inputs. Exit service and admission also preserve the componentwise order under more sends. Hence sending every slot dominates every alternative in both cumulative exits and terminal residents.

For one relay write $u,v$ for entry and exit reliabilities, $a=u(1-v)$, $c=(1-u)(1-v)$. Under common redraw let $x_n$ denote the probability that the relay ends epoch $n$ full. One sweep maps its bit $q$ to $(q\vee X_1)(1-X_2)$ and repeating that sweep fixes it. Thus $x_1=a$ and $x_{n+1}=(1-r)x_n+r(a+cx_n)$. The exact optimum is

$$
 uv+\frac{a+ru\sum_{n=1}^{E-1}(1-v-x_n)}{bE}.
$$

Only the first slot of the first epoch or a redraw epoch can depart from the all-live admission count. On redraw its expected admission is $u(1-x_n)$. The long-horizon extra term is $ruv(1-u)(1-v)/(b(v+a))$, equal to $r/(12b)$ for fair bits.

For any number of relays and either clock the following exact recursion also works. Start the law of $(X,q)$ at fresh bits and empty queues. For each state run $b$ saturated sweeps, add its probability times its admissions to the total, and distribute its probability over the next masks by the given transition kernel, keeping its final queues. Iterate $E$ times and divide by $bE$. For $r=1/2$, $b=2$, $E=4$ the fair results with drain are

| Random links | Internal relays | Common clock | Separate clocks |
|---|---|---|---|
| 2 | 1 | $2475/8192$ | $9861/32768$ |
| 3 | 2 | $30675/131072$ | $983695/4194304$ |

## Which posterior to use

With independent clocks the full history factorizes by link and only the latest bits $W_i$ matter. In the limit

$$
 p_P=\prod_{i\in P}\big[s_i+z_i(W_i-s_i)\big].
$$

At finite ages substitute $(1-r)^{a_i}$ for $z_i$. With common resets use the [history filter](age-structure.md). Sort ages upward and let $F_k$ be the first $k$ labels. For the age $T$ of the last reset and $a_1\le\dots\le a_d$, put $Z_i=\Pr(T\ge a_i\mid\mathcal H)$, $Z_0=1$, $Z_{d+1}=0$. Then

$$
 p_P=\sum_{k=0}^d (Z_k-Z_{k+1})
   \prod_{i\in P\cap F_k}W_i\prod_{i\in P\setminus F_k}s_i .
$$

Conditional on a reset date the older reports concern earlier draws. Ties have zero intervening mass. At equal ages with $z=1/2$, two fair live reports give joint probability $5/8$ although the two marginal posteriors multiply to $9/16$.

**Two parallel paths.** With one entry available, $H=\mathbb E\max(p_{12},p_{34})$ in limiting notation. Write $w_1=s_1s_2$, $w_2=s_3s_4$. Then $Y=1-(1-w_1)(1-w_2)$. With identical $w_j=w$ and common clock and age, $H=(1-z)w+zY$. Thus with four fair bits $H=1/4+3z/16$. If both entries can be used, $H=Y=w_1+w_2$ for all delays, also attained with queues alone.

An unequal-age example uses four fair bits and $(z_1,z_2,z_3,z_4)=(1/2,2/9,2/9,2/9)$. On the common clock the younger report remains unchanged over the gap with probability $\sqrt{4/9}=2/3$. Let $t$ be the posterior probability of no redraw since the slow date. Bayes gives $t=1/3$ on silence and $0$ after a visible change. The two path scores are

$$
 \tfrac18+(\tfrac12-t)W_1/2+tW_1W_2,
 \qquad (1-t)/4+tW_3W_4.
$$

For $(1,0,1,1)$ the second wins on silence and the first after a change. Average the maximum over the sixteen equally likely reports and the two history cases. This gives $187/576$ with full history. Using just the latest reports fixes $t=2/9$ and gives $371/1152$. Independent clocks give $61/192$ from the product formula.

## What the queue sender can learn

**Reliable entrance.** With a reliable first hop and all uncertain links downstream, select a path for $2m_P+1$ slots and read its final occupancy. On a constant mask empty means the whole route works. Indeed a failed downstream edge traps a packet, or there was already a packet upstream of the failure. With all links working the route clears. Repeat for all usable paths and serve an optimal live choice. This applies to any downward-closed entry menu, so singleton tests are feasible.

**Admission or delivery feedback.** With a random entrance one may instead count actual admissions during the test. More than $m_P$ successes distinguish a live path by the stretch bound. Tagged delivery counts also suffice. At most $m_P$ old packets can exit past a broken edge, and on a live route at least $m_P+1$ of the tested slots deliver. For held senders round each test up to whole epochs and use the feedback at the following boundary.

For both tests, scan at the start of every $L$ epochs. For a scan lasting $K$ epochs the shortfall from $Y$ is bounded by $\varepsilon+M(K/L+K/E+Lh)$ for $L\ge K$, where $M$ is the largest menu size in routes per selection. Charge entire blocks with any redraw inside and all test slots otherwise. At $L\asymp r^{-1/2}$ this vanishes. One report of the test result per path per block, or all occupancies or receipts during the tests, costs only $O(1/L+1/E)$ extra attempts per traffic slot at fixed cost per bit and fixed graph. This concerns throughput and signalling overhead. Automatic retries still cost attempts.

### Two random links per path, pre-slot occupancy alone

Take two disjoint routes with identical entry probability $u$ and exit probability $v$, one entry per slot, and **common resets**. An empty relay after an attempted send to an empty relay could mean immediate delivery or failure at entry. There is no admission receipt. Put

$$
 a=u(1-v),\quad c=(1-u)(1-v),\quad
 \theta=\frac{a}{a+v}.
$$

The exact limiting queue capacity is

$$
 \boxed{Q=(1-\theta)^2uv(1+a)+[1-(1-\theta)^2]uv(2-v).}
$$

**Upper bound.** At a redraw condition on all past masks and queues. For each path grant the sender the post-sweep occupancy that a test on that path would give. This two-path observation dominates every actual sequence of pre-slot observations until the next redraw. A full relay stays full or drains according to its exit, even if unselected. An empty one stays empty until tested, and after a test the observed state stays fixed. This also covers the first slot of the stretch by giving the information early.

If previously empty, a relay tests empty with probability $1-a$, with conditional path success $uv/(1-a)$. If previously full it drains with probability $v$, with conditional success $u$, higher than the former posterior. All remaining full relays have success zero. Conditional on neither being previously full, the expected best score is $uv(1+a)$. With one previously full it is $vu+(1-v)uv$, and with both full it is $u[1-(1-v)^2]$. The last two are both $uv(2-v)$, weakly greater than the first.

For comparison, test both relays on every slot without entry contention. This auxiliary process dominates the actual occupancies pathwise by monotonicity of $(q\vee X_1)(1-X_2)$. At redraws each of its bits has transitions $0\to1$ with probability $a$ and $1\to0$ with probability $v$, independently across routes. Start the comparison before the first draw at independent Bernoulli $\theta$, its invariant law. Since the bound increases with the previous occupancies, averaging gives $Q$ as an upper bound on opportunities. The stretch estimate transfers it to deliveries.

**Attainment without redraw flags.** Every $L$ epochs probe each path once in two consecutive slots. Otherwise choose an empty relay, giving priority among empty relays to the one most recently seen to drain from full. Break ties consistently and idle if both are full. Once both tests have occurred on a stretch, every newly discharged relay outranks every one that started empty. Thus the policy chooses a conditional maximizer from the upper bound for the actual starting queues. A discharge at the first slot is visible before the next decision. On stretches with no discharge all empty candidates tie.

Here are details controlling the comparison to stationary occupancies. Given the reset calendar, for a fixed relay let $e_j$ be the probability that actual and auxiliary states differ just before draw $j$, counting startup as draw one. On a stretch of at least $2L$ epochs, both paths get tested. Disagreement persists only when entry and exit both fail. For shorter stretches bound it by one. Hence $e_{j+1}\le c e_j+\mathbf1_{\{\text{stretch }j\text{ short}\}}$. Summing to the last draw gives at most $(1+N_{\rm short})/(1-c)$ for $\sum_j e_j$, counting only completed short stretches. Their expected number is at most $(1+rE)2Lr$. Each draw's remaining stretch length, truncated at the horizon, has conditional mean at most $1/r$ given its start and past. Thus the expected fraction of epochs starting from mismatched draw states is $O((Er)^{-1}+rL)$ for the two paths together. Testing and waiting for both probes after draws cost $O(1/L+Lr+L/E)$. Choosing $L\asymp r^{-1/2}$ proves attainment.

For fair bits $\theta=1/3$ and $Q=25/72$. This exceeds the equal-age held rate exactly for $z<14/27$. With separate link clocks the redraw argument giving this particular $Q$ does not apply. The pathwise bound, held formula, live rate and feedback tests above still apply.

## Series and parallel composition

One extension allows shared edges. Give each route its **own** unit buffer at each internal vertex and commit each admitted packet to that route. Reserve whole edge-disjoint routes per slot. On a conflict an unreserved route freezes. Disjoint routes can keep retrying by extending the reserved set with routes that perform a complete internal sweep without entry. Only complete sweeps are used, so deleting frozen slots on each route gives the same stretch proof and the same tests. This is a change of service convention for shared edges.

For one entry and all source-to-sink paths available, apply the [common optimal action test](age-payoff.md) to these scores. At each realization of the fast links (scaled age zero), discard paths blocked by a fast link. Among remaining paths take their sets of stale edges. If there are any paths left, **one of those sets must be contained in all the others** for zero loss. Indeed, making only the stale edges on any one candidate live forces a universal choice to use a subset of that candidate's stale edges. Conversely such a least set always wins whenever any route works. The same necessity holds for independent clocks since every completion on positive-age bits retains positive conditional probability.

For a two-terminal series–parallel expression with a different nondegenerate link at every leaf, this becomes a local criterion.

**$H=Y$ exactly when no parallel composition has stale edges in two different children.**

In series, concatenate the universally optimal choices. At a parallel node choose any working entirely fast child if available. Otherwise only the possible single child containing stale edges can help, so recurse there. Conversely choose two children with a stale edge each. In each take a path through its designated edge and extend them to full paths $P,Q$ using the same exterior. Make exactly the fast edges of $P\cup Q$ live among fast edges. In separate completions make only the stale edges of $P$, then only those of $Q$, live. Each completion works. The intersection of the live graphs has no terminal path. Within the chosen parallel node only two simple paths were enabled, in disjoint children, and each has lost an edge. At every parallel ancestor all alternative branches were disabled. This proves incompatibility. Reliable auxiliary entrance hops may be placed in series outside the expression.

### One physical buffer per vertex with rerouting

There is a second model in which **the same parallel criterion holds but the formula for $H$ changes**. Choose one whole path for all $b$ slots of each epoch. Sweep only its edges from source to sink. Other queues freeze. Each internal vertex holds one packet across all paths, and any resident there can use the selected output. Allow idling. The [finite cycle calculation](age-payoff.md) applies. For each possible fixed mask keep a copy of the queues, apply each command to all copies, and take the mean deliveries per slot in each copy on each simple cycle of this joint state graph. Maximize the posterior expected cycle mean, then average over histories. The required initial-state bound follows by sandwiching any two queue states between empty and full. Every scheduled update is monotone, larger queues can only reduce admissions and increase departures, and conservation bounds the cumulative departure difference by the number of buffers.

On a fixed mask the optimum is one if a working path exists and zero otherwise. Indeed a broken cut bounds the possible deliveries by the initial stock beyond it. A universal path therefore still suffices. For necessity use the two completions above. On the first, sustained rate one requires that **every** command in an optimal cycle select the first designated child. Every delivered unit of steady flow must cross that child. No other child has a working connection across the parallel node, no parallel ancestor allows a bypass, and at most one unit per slot can enter this child when it is selected. Formally the period's transfer counts are a conserved flow, which decomposes on the acyclic graph into working terminal paths. On the second completion every command must instead select the other child. The two sets of optimal cycles are disjoint. This gives strict loss by the same common-action test on cycles. A reliable entrance or path-tagged delivery feedback still permits the tests above on a repeatedly selected path.

### An exact shared-relay calculation

Put two parallel input arcs and two parallel output arcs around one shared relay. Let all four bits be fair and independent on a common redraw and take equal ages with survival $z$. A command picks an input and an output. Write $g=(1-z)/(16b)$. Then

$$
 \boxed{H=\frac{1-z}{4}+\frac{9z}{16}+\frac{g}{2}
             +\frac12\max(0,g-z/2).}
$$

In particular the blind optimum is $1/4+1/(16b)$, strictly above the best blind fixed-path opportunity $1/4$. At $z=1/2$, $b=2$ the rate is $53/128$.

To see this, fix the reported mask $W$. The posterior is a mixture of the fresh law with weight $1-z$ and $W$ with weight $z$. Study a repeated word of $N$ commands, omitting any frozen idle epochs, which cannot improve the rate. Count in periodic operation from empty, ignoring bounded transients. Under the fresh law the mean all-live command rate is $1/4$. Such a command delivers every slot even if the relay starts full. The only extra delivery is one at the beginning of a command with dead input and live output when a resident is present. In recurrent operation this requires the opposite input to be live and opposite output dead. Otherwise no resident can have been stored. Thus each command gets an extra on at most one of sixteen masks. Alternating two diagonally opposite pairs attains this bound every epoch, yielding the extra $g$ after weighting.

On seven reports there is no working pair, and on one all pairs work. Alternation attains both the fresh bound and the reported-mask optimum on each of these eight reports. For any of the other eight, fix a dead input or dead output in $W$. Suppose $k$ commands use that arc. Their presence limits the rate on $W$ to $1-k/N$ by counting admissions or departures. There are at most $2k$ extras summed over the sixteen fresh masks in a period. Each extra needs a distinct earlier storage command using the diagonally opposite pair. Match the receiving epoch to the epoch that stored its resident, cyclically. Each epoch can receive at most one such match and supply at most one, since either role determines its unique mask. One endpoint of each match uses the fixed dead arc.

Consequently the gain above $(1-z)/4+z$ on these reports is at most $g\min(1,2k/N)-zk/N$. Its maximum is attained either by repeating a working pair or by alternating that pair with its diagonal opposite. The latter gives rate $1/2$ on $W$ and the full fresh bonus. Averaging over the reports proves the formula. At the threshold $z=1/(8b+1)$ the two words tie on those eight reports.

## Exact checks

Run [age_series.py](../../scripts/experiments/age_series.py) with Python. It checks 43,520 six-slot schedules from arbitrary initial loads, computes the finite examples, enumerates the mixed posterior law and verifies the occupancy comparison on nine reliability pairs. All 7,882 stale splits of ordered binary series–parallel expressions on one through five leaves agree with intersection of the winning path sets on every observation, with 4,284 strict gaps. The script replays the shared relay for $b=2,3,7$ and checks the formula by maximizing cycle means on its 11 reachable joint states at $z=0,1/100,1/(8b+1),1/2,1$. The general coupling and limit arguments are written proofs.

## Connected nodes

- Uses [An age–capacity theorem for scheduled networks with finite storage](age-payoff.md)
- Uses [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Uses [When dated reports determine capacity](age-structure.md)
- Enables [Independent fresh links always give a product of path posteriors](../friction/age-product.md)
- Enables [How much can queues reveal on many parallel routes?](age-many.md)
- Enables [Which reports should be refreshed?](age-refresh.md)
- Enables [What a live mask saves over queues](age-mask.md)
- Enables [Which comparisons survive paid signalling, receipts and short runs?](../oracles/age-robust.md)
- Enables [Delayed departure counts cap the effective age of every report](age-receipt.md)
- Enables [The value of delayed path receipts on independent link clocks](tree-ack.md)
- Enables [Independent clocks let queues approach live service](tree-clk.md)
- [Research index](../../INDEX.md)
