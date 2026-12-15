---
id: "proof-age-scale"
title: "Growing the route pool changes the delay threshold and the cost of using it"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 1
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-age-many", "proof-age-receipt", "oracle-age-robust"]
enables: ["proof-age-log", "proof-age-joint"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_scale.py", "command": "python scripts/experiments/age_scale.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Growing the route pool changes the delay threshold and the cost of using it

**Target 1, rungs 3–5.** On parallel routes the number of buffers relative to the mean redraw interval decides how much service a delayed controller can get by sending into blocked relays. For fair links and two slots per commitment, the age at which queue feedback overtakes optimal report-only throughput moves from **$\log 3$ to $\log 5$** mean redraw intervals. The extra throughput in the larger network costs order $1/r$ transmissions per delivery. A bounded price restores the first threshold in a precise sense below.

## One simultaneous limit

Use the [parallel two-link model](age-many.md). At each common redraw the $d$ independent routes have independent entry and exit bits with probabilities $u,v$ strictly between zero and one. Boundary flags are independent Bernoulli draws of parameter $r$, independent of fresh masks and private coins. Every flagged redraw starts a stretch even if it reproduces the previous mask. The mask copies between draws. Each route has a private unit store. At most one entrance is attempted per slot, before all residents try their exits, including new residents. A rejected send counts as an attempt. Entrances have saturated supply. Start empty and count a final successful drain, so deliveries equal admissions. Count all first-hop attempts, exit attempts and drain transmissions.

The held sender chooses one route or idles for each whole epoch of $b\ge2$ slots. It receives the entire stationary link history at a common delay $A$, without receipts or queue readings. The queue sender observes only pre-slot occupancies and its own actions and may change offers each slot. Both have independent coins. Switching at allowed times is free. Take **any** sequence
$$
 d\to\infty,\qquad r\to0,\qquad Er\to\infty,\qquad rA\to\alpha\in[0,\infty]
$$
with $E$ traffic epochs, fixed $u,v,b$, and $r$ the redraw probability at a boundary. Set
$$
 p=uv,\quad a=u(1-v),\quad z=e^{-\alpha},\quad
 L=z+(1-z)p,\quad U=L+(1-z)a/b .
$$

Write $H$ and $Q$ for finite optimal expected deliveries per traffic slot with held and queue control. Let $y$ denote a policy's rate. Then

| Regime | Held | Queue | Live |
|---|---:|---:|---:|
| $dr\to0$ | $L$ | $u$ | $1$ |
| $dr\to\infty$ | $U$ | $u$ | $1$ |
| $dr\to\lambda\in(0,\infty)$, $\lambda p\ge\alpha$ | $U$ | $u$ | $1$ |
| $dr\to\lambda\in(0,\infty)$, $\lambda p<\alpha$ | $L\le\liminf H\le\limsup H<U$ | $u$ | $1$ |

Entries without inequalities denote limits. For the first two regimes the queue rate is strictly higher precisely when
$$
 \alpha>\log\frac{1-w}{u-w},
 \qquad w=p\ \text{or}\ w=p+a/b
$$
respectively. Equality gives a tie. For a delay of $h$ hops at $\ell$ epochs per hop, substitute $\alpha=\lim rh\ell$. The threshold depends on both propagation delay and the number of possible forwarding routes.

## Accounting for trapped packets

Let $\tau$ count expected admissions behind a dead exit per traffic slot, $f$ expected failed exit attempts per traffic slot, and $m_j$ expected resident count at epoch end, with $m_0=0$. A trapped packet stays until a draw with working exit. If $T_j$ counts new trapped admissions in epoch $j$, then
$$
 m_j=(1-rv)m_{j-1}+\mathbb E T_j,\qquad
 bE\tau=rv\sum_{j=0}^{E-1}m_j+m_E,\qquad m_E\le b/(rv).
$$
Every surviving old resident fails in all $b$ slots. Every failure belongs to an epoch-end resident. Hence
$$
 (1-rv)\sum_{j=0}^{E-1}m_j\le E f\le\sum_{j=1}^{E}m_j,
 \quad
 \tau\le\frac{rv f}{b(1-rv)}+\frac1{Erv},\quad
 rf=\frac b v\tau+o(1).                                      \tag{1}
$$
The last error vanishes uniformly, using $\tau\le1$, $r\to0$ and $Er\to\infty$. A held command can trap at most one packet per epoch, giving $m_j\le1/(rv)$ for that sender.

If $P$ is expected attempts divided by expected deliveries, then $2y+f\le yP\le 1+y+f$. There is exactly one successful exit per delivery including recovery, and the entrance uses at most one attempt per slot. Thus (1) also determines $rP$ whenever $y$ stays bounded away from zero.

## Queue ceiling and its price

On each constant stretch condition on the calendar, the past, private coins, all current exit bits and only the entrance bits behind dead exits. These determine all occupancy observations and commands on the stretch. An attempted entrance to a vacant working exit leaves no trace whether it succeeds or fails. To bound **admissions**, consider a selected vacant relay before the offer.

* With a live exit its entrance retains probability $u$.
* With a dead exit its entrance is unobserved if no attempt has been made there since the draw and the store started empty. If already tested and still empty its entrance is dead. A relay that started full cannot become empty with this exit.

For the second bullet integrate the untested entrance back out, since the event of selecting it for the first test does not depend on that bit. Thus $y\le u$ at every finite horizon. For the reverse bound, use only the first $m$ routes, keeping $m$ fixed before taking the simultaneous limit. Their attainable [rate $Q_m$](age-many.md) tends to $u$ as $m\to\infty$. This proves $Q\to u$. Likewise a live observer attains a rate tending to one by restriction to any fixed number of routes and then increasing that number.

A stronger upper bound controls price. Write $h_0=uv/(1-a)<u$. Given $k$ residents at the last draw start, allow the queue sender to see every post-test occupancy in advance. The [conditional opportunity bound](age-many.md) is
$$
 G(k)=u[1-(1-v)^k]+(1-v)^k h_0(1-a^{d-k})
 \le u-(u-h_0)(1-v)^k .
$$
The mean starting count weighted by the lengths of the stretches equals
$$
 \frac1E\sum_{j=1}^{E-1}m_j[1-(1-r)^{E-j}]
 \le f/(1-rv).
$$
Indeed a draw after epoch $j$ is the last draw at epoch $n>j$ with probability $r(1-r)^{n-j-1}$, independently of the earlier inventory. Startup contributes zero. Use Jensen's inequality on the convex decreasing exponential and add the trapped admissions to bound actual deliveries.
$$
 y\le u-(u-h_0)(1-v)^{f/(1-rv)}+\tau.                       \tag{2}
$$
Consequently no bounded price can reach $u$, although every smaller fixed floor is attainable at a bounded price using a fixed number of routes. For a limiting rate $y<u$ and finite limiting failure rate, $f\ge\log((u-h_0)/(u-y))/|\log(1-v)|$. The [matching policy](age-log.md) gives the sharp leading coefficient of the logarithmic price as the floor increases to $u$.

## Two upper bounds on held control

Put $z_r=(1-r)^A$, $L_r=z_r+(1-z_r)p$ and $U_r=L_r+(1-z_r)a/b$. All choices at a given epoch are determined by the report history and tape. On no redraw since the report, allow rate one. Otherwise the present mask is a fresh sample independent of these data. The chance of a selected working route is then at most $p$. So the expected opportunity rate, counting selections of routes with both links live, is at most $L_r$.

Actual admissions are at most opportunities plus trapped admissions. Even from empty a fresh route gives at most $b$ admissions if working and one if only its entrance works. Starting occupied cannot improve this. Therefore
$$
 y\le \min(L_r+\tau,U_r).
$$
On every constant stretch at most $d$ packets can be trapped. Thus $\tau\le d[1+(E-1)r]/(bE)$ vanishes when $dr\to0$.

### A baseline with bounded price

Choose the lowest reported working route and idle if none. The opportunity rate is exactly $L_r[1-(1-p)^d]$. An opportunity can be lost only in the first slot after a change of mask or command. Both have probability at most $r$ per boundary. The expected lost rate is at most $2r/b$.

The selected route costs at most two attempts per slot. Charge exit attempts on all other residents to their last retirement from selection. There is at most one new retirement per reported redraw. At each retirement at most one packet remains, with expected further work at most $1+b/(rv)$ even conditional on current information, by independent future draws and automatic service. Count a packet at most until its next selection or departure. Terminal drain of all residents costs at most $m_E/(bE)$ per traffic slot. Thus the price stays bounded, with limiting superior at most $(2+1/v)/L$.

### Many available stores

Choose uniformly among all reported working routes and use any route if none. With $M\sim\mathrm{Binomial}(d,p)$ reported working routes, the expected empty-start rate is at least $U_r\Pr(M>0)$. A full initial store costs at most one admission in the epoch. Even with dependence between occupancy and reports, the probability of picking a full store is at most
$$
 \Pr(M<dp/2)+2/(drv p).
$$
Use the held inventory bound and uniform sampling conditional on the reports and state. This proves attainment of $U$ when $dr\to\infty$, even for infinite scaled age. The opportunity rate tends to $L$ and $\tau\to U-L$, since the only possible missed opportunity is that first blocked entry.

### Where the upper plateau begins

Suppose $dr\to\lambda\in(0,\infty)$. For $\alpha=0$ the baseline suffices. If $0<\alpha\le\lambda p$, fix $0<\eta<1$ and put $k=\lfloor(1-\eta)A\rfloor$. Choose a reported working route unused in the last $k$ epochs whenever possible. Failure requires $M\le k$, of vanishing probability since $k/d\to(1-\eta)\alpha/\lambda<p$.

On success the route's exit was live at its report date. If it stayed live through the epoch just before the $k$ unused epochs, its store is empty now. For report dates before traffic use the empty initial state. The error probability is at most $(A-k)r$ by charging any redraw in the intervening gap. This is an unconditional charge, so no independence from the selection is needed. Let $\eta\downarrow0$ to attain $U$, including equality at the threshold.

Conversely take $\lambda p<h<\alpha$ with $h$ finite. Divide traffic into blocks of $n=\lfloor h/r\rfloor$ epochs. A last incomplete block has vanishing weight. Each block's dated reports come from a window strictly before it. With probability bounded away from zero that entire window has no internal redraw and the number of reported working routes satisfies $M\le(1-\gamma)n$ for some fixed $\gamma>0$. This follows from $dp/n\to\lambda p/h<1$, concentration and independence of the draw calendar. Fix those histories and the private tape. All $n$ commands are determined.

Compare each epoch with an upper score of one on no redraw since **its own** report, and otherwise the empty-start score of the actual selected route on the current mask. This dominates admissions pointwise and has unconditional expectation at most $U_r$. Two cases give a uniform strictly positive average deficit on the indicated windows.

* If at least $\gamma n/2$ commands do not use reported working routes, charge epochs of this kind on no redraw since their respective reports. Conditional on the window this probability is at least $(1-r)^A$ for each epoch. Each such choice loses at least $1-1/b$. This proves the claim for finite $\alpha$.
* Otherwise at least $\gamma n/2$ uses of reported working routes repeat an earlier use in the block. With probability bounded away from zero there was a redraw in the separating gap and no internal redraw during traffic in this block. Its conditional probability is $(1-(1-r)^{A-n+1})(1-r)^{n-1}$. The common traffic mask is then fresh. Every repeated use loses the empty-store bonus $1/b$ when only that entrance works and its exit is dead, an event of probability $a$.

For $\alpha=\infty$ use a finite $h>\lambda$ instead. Irrespective of reports at most $d$ distinct commands can make a first nonidle use, so a positive fraction are repeats or idle. On the separating-redraw event repeats have the same loss. For idle commands use the empty-start score of a fixed route as their upper score on a redraw, giving expected deficit $p+a/b$. This modification still dominates and respects $U_r$. These bounds prove strict separation from $U$. The entire curve below the plateau at finite positive $\lambda$ remains open.

## Price at a required rate

In **all** regimes the largest limiting held rate with uniformly bounded price is $L$, by (1) and the baseline. The supremum of queue rates with bounded price is $u$, unattained at a single finite bound. Thus if $L<\rho<u$, a queue sender can meet the floor at bounded price, while a held sender must either miss it or pay a diverging price.

In either regime attaining $U$, let $0<\rho\le U$ with vanishing floor shortfall allowed. The optimal scaled held price, meaning the infimum of limiting superior $rP$ over sequences with $\liminf y\ge\rho$, is
$$
 \boxed{\displaystyle \frac b v\,\frac{(\rho-L)_+}{\rho}.}
$$
Indeed $\tau\ge y-L_r$ and the right side is increasing in the rate. Apply (1) along converging subsequences. For attainment above $L$, randomize once at startup between the baseline and a policy attaining $U$ with opportunity rate tending to $L$ and negligible loss of live entries. The two constructions above have exactly these properties, using a diagonal choice $\eta\downarrow0$ sufficiently slowly in the plateau case. The mixture attaining $\rho$ has $\tau\to\rho-L$. At or below $L$ use the baseline alone. For fair links, $b=2$ and $z=1/4$, $L=7/16$, $U=17/32$ and the optimal coefficient at $\rho=1/2$ is $1/2$.

## Checks and limitations

[age_scale.py](../../scripts/experiments/age_scale.py) propagates the exact joint law of occupations and delayed reports through twelve finite experiments, checks the inventory identities, and enumerates all 729 five-epoch repeat tests with two routes, three commitment lengths and optional idling. The simultaneous limits are written arguments. A fixed per-slot sensing fee leaves the logarithmic leading coefficient and these bounded versus diverging conclusions intact. A per-bit fee on the entire growing vector is different. The queue policies can monitor a chosen subset, and the price bound near $u$ assumes free observations. An informed controller with service receipts is a different information model. In particular, **prompt aggregate receipts remove the queue throughput advantage in every regime here**. For each fixed $m$, ignore all but $m$ routes. The [fixed-graph receipt theorem](age-receipt.md) gives $1-(1-p)^m$ if the scaled receipt delay is zero. Then increase $m$. No uniform convergence of the receipt theorem in $d$ is needed. At a positive scaled delay $\delta$, the same argument gives a lower bound $p+(1-p)e^{-\min(\alpha,\delta)}$. For $dr\to0$ this is exact, since the full mask history through the receipt cutoff bounds opportunities and $\tau\to0$.

## Connected nodes

- Uses [How much can queues reveal on many parallel routes?](age-many.md)
- Uses [Delayed departure counts cap the effective age of every report](age-receipt.md)
- Uses [Which comparisons survive paid signalling, receipts and short runs?](../oracles/age-robust.md)
- Enables [The queue price near the entrance ceiling](age-log.md)
- Enables [One queue policy beats both held optima below a mean redraw interval](age-joint.md)
- [Research index](../../INDEX.md)
