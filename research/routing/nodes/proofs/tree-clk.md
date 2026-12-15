---
id: "proof-tree-clk"
title: "Independent clocks let queues approach live service"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-age-many", "proof-age-series", "proof-age-log", "oracle-age-literature"]
enables: ["oracle-tree-remote"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/tree_clk.py", "command": "python scripts/experiments/tree_clk.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent clocks let queues approach live service

**Target 1, rungs 3–5, and Target 2a.** Change only the clocks in the [many-route experiment](age-many.md). The common-clock ceiling is $u$. On independent clocks the rate approaches one. For $E$ epochs, $d$ routes and redraw probability $0<r<1$, write $Q(E,r,d)$ for the optimal expected deliveries per traffic slot. Uniformly for $Er\ge1$,
$$
 \boxed{1-Q(E,r,d)=\Theta_{u,v,b}\big(d^{-1/2}+r^{1/3}\big).}             \tag{1}
$$
In particular the traffic limit $Q_d$ at fixed $d$ has $1-Q_d=\Theta(d^{-1/2})$. At fixed $r$, even arbitrarily many routes leave a gap of order $r^{1/3}$ once $d\ge r^{-2/3}$. Three **paid** queue readings per probe suffice for (1). Near one, the minimum attempts per delivery grow quadratically in the reciprocal rate gap.

## Timing and observations

In each of $b\ge2$ slots per epoch a saturated sender may offer one packet on one route, or idle. Route $i$ has its own unit relay. A live entrance admits into an empty relay. All occupied relays then try their exits, including new residents. A failure leaves the packet for compulsory retries every slot, with no cap. Start empty and count a successful final drain, so deliveries equal admissions. Count every entry and exit attempt, including failures and the drain. Entry and exit bits are independent stationary Bernoulli variables of means $0<u,v<1$, fixed within each epoch. At every boundary each bit independently redraws with probability $r$, otherwise copying. This is the on/off case of lossy links.

The sender sees pre-slot occupancies, its actions and private randomness. Switching is free. It gets **no** receipt, link acknowledgement, redraw flag or mid-slot reading. Immediate delivery and entry failure both leave an initially vacant relay empty. This restriction isolates the clock effect. On a fixed graph in the traffic limit $r\to0$, $Er\to\infty$, [admission receipts or live masks](age-series.md) give $1-(1-uv)^d$ on either clock. We allow free occupancy information for the converse and charge actual entry airtime in the three-reading construction.

## When a long history helps

A **fill** is an empty-to-full change between consecutive sweeps, including the final traffic update. Its packet subsequently causes a **discharge** from full to empty if traffic continues. At a uniformly sampled traffic slot let $A$ be the least age in epochs of any fill whose discharge was observed before the decision, infinite if absent. Age counts from the fill, including the time spent full.

For a policy of rate $y$, put $\eta=1-y$ and let $N$ denote the expected total fills. Then
$$
\begin{aligned}
 \eta &\ge (1-u)\,\mathbb E[1-(1-r)^A],\\
 \Pr(A\le n)&\le \frac{N}{E}\sum_{k=1}^n [1-(1-rv)^k]
 \le\frac{N}{E}\,rv\,n(n+1)/2 .
\end{aligned}                                                     \tag{2}
$$

For the first inequality disclose every exit through the decision. Given these values, the tape and the observations, the only restrictions on entrance histories are the bits read by offers to empty relays behind dead exits. Indeed replay fixes the actions, and each such test reads the entrance exactly. All other sweeps have the same occupancy for either entrance value. Thus the last such test, of value $x$ and age $k$, gives exactly $u+(x-u)(1-r)^k$ by the Markov property and independence. In the absence of a test the forecast is $u$. A last positive test at a currently vacant relay requires a completed fill, so $k\ge A$. A negative test cannot raise the forecast. Idling and offering to a full relay cannot improve this bound. It applies to actual admissions even at fixed $r$.

After each fill the delay $D$ to discharge in epochs is geometric with parameter $rv$, conditionally on the entire past through that fill. Extend the clocks beyond the horizon. A fill can witness at most $b$ slots of each age $1\le k\le n$, only if $D\le k$. Taking expectations gives (2) without independence of the sender's successive tests.

### Two bounds on fills

First, a store attempted every slot dominates the actual one by monotonicity of $(q\vee I)(1-J)$ in old occupancy $q$ and the product $I$ of offer and entrance bits, with exit bit $J$. Run these comparison stores in stationarity. Their full probability after a sweep is
$$
 \mu_r=\frac{u(1-v)(1+v-rv)}{u+v-ruv},\qquad
 \mu=\lim_{r\to0}\mu_r=\frac{u(1-v)(1+v)}{u+v}.
$$
Indeed the conditional full probability $p$ at $(I,J)=(0,0)$ obeys $p=(1-rv)[ru+(1-ru)p]$ by reversing the two stationary bit chains. Each comparison store ends full at $(1,0)$ and empty at a live exit. So $\mu_r=u(1-v)+(1-u)(1-v)p$. Every end-of-epoch resident discharges at the next epoch with probability $rv$. Fills equal discharges plus final stock. Hence
$$
 N/E\le d(E^{-1}+rv\mu_r).
$$

Second, take $H=\lceil1/r\rceil$. Call a fill cold if there was no fill on that route in the preceding $H$ epochs. Two fills on a route cannot occur in the same epoch. Each other fill requires its immediate predecessor to have $D\le H$. The expected number of cold fills is therefore at least $(1-rv)^H N$. This factor is at least $(1-v)^2$ by concavity of $\log(1-rv)$ in $r$. Each cold fill requires an attempt identifiable as cold **before** the send. By the same test argument, each such attempt loses at least $(1-u)[1-(1-r)^H]$ in conditional expectation. Consequently $N/E\le C_{u,v} b\eta$.

Together these give $\Pr(A\le n)\le C n^2\min(dr^2,r\eta)$ for integers $n\ge0$. Take $n$ the floor of a small positive multiple of $\max\{1/(r\sqrt d),1/\sqrt{r\eta}\}$. The probability is at most $1/2$, while $A>n$ costs at least $(1-u)[1-(1-r)^{n+1}]$. Thus $\eta$ is at least a constant times $\min(1,\max(d^{-1/2},\sqrt{r/\eta}))$, proving the lower bound in (1).

## Three queue readings and a blind run

Use only $m=\min(d,\lfloor r^{-2/3}\rfloor)$ routes. It suffices to treat $m\ge64$, since otherwise a constant times the claimed gap covers one. Set
$$
 L=4+\lceil1/(rm)\rceil,\qquad P=mL,\qquad
 h=L\lceil\sqrt m\rceil+1,\qquad W=L\lfloor m/4\rfloor .
$$
Thus $1\le rP\le6$, $rW\ge1/8$, $h+2<W$ and $rh=\Theta(m^{-1/2})$.

Probe routes cyclically at epochs $x=1,1+L,\ldots$. For this construction a scheduled neighbour can return one reliable pre-slot queue bit in place of an entry offer. Exit sweeps continue as usual. Reserve three whole epochs per probe, with distinct residues modulo $L$.

* At $x$ read the queue before the first slot. If empty, attempt entry in the last slot. Make no other offers this epoch.
* At $x+1$ read before the first slot to detect the fill.
* At $x+h+1$ read before the first slot to detect a discharge. Neither reading epoch has any entry offers.

A certificate requires the readings empty, full, empty. In an ordinary epoch $t$, choose the latest certified probe with $h+2\le t-x\le W$. Use its route for every slot without further information, idling if there is none. A route is unused between its probe and certification since its previous eligibility has expired. Thus a certificate implies a live entrance and dead exit at $x$, followed by at least one live exit in epochs $x+1,\ldots,x+h$.

Here is the independence argument for a fixed $t$. The eligible probe dates in this window concern distinct routes. Condition on the full physical history through epoch $t-2W$ if positive. For each of these routes, any previous eligibility ended by $x-P+W\le t-3W$. It therefore has at least $W$ quiet epochs from that history to its probe, with only automatic exits. Its certificate depends only on its own subsequent link path. The same holds for earlier $t$ from the empty start, when these are all first probes.

The conditional chance of the initial fill is bounded below by a positive constant. For an arbitrary old store require the exit live halfway through the quiet gap to clear it, then dead at $x$, and the entrance live at $x$. Each requirement has uniformly positive probability by the bit transitions and $rW\ge1/8$. At startup use stationarity and the empty store. Given a fill, the last reading succeeds with probability $1-(1-rv)^h\ge c/\sqrt m$. Hence the certificates are conditionally independent with success probabilities at least $p=c'/\sqrt m$.

Given the chosen certificate and date, the chance of losing service in epoch $t$ is at most $2r(t-x)$. Indeed it suffices that the entrance did not redraw after $x$ and the exit did not redraw after its **first** recovery through $t$. The certificate tests only whether this first recovery occurred by $x+h$. Other certificates concern independent paths in the conditioned window. On this sufficient event repeated service has left no resident to block the sender.

Search backwards from the newest eligible date. The chance of missing the first $j$ available dates is at most $(1-p)^j$. Thus the expected age, counted as zero if no certificate is found, is at most $h+2+L(1+1/p)$. Once the full window is available it contains at least $c''m$ dates, giving absence probability at most $\exp(-c''' \sqrt m)$. During startup the number available grows by one every $L$ epochs, so the sum of absence probabilities before a full window costs at most $h+2+L(1+1/p)$. Finally reserved epochs cost at most $3/L+3/E$. Using $Er\ge1$, the total loss is
$$
 O\big((r+1/E)(h+L/p)+e^{-c'''\sqrt m}+1/L+1/E\big)
 =O(m^{-1/2}+rm).
$$
This proves (1) even charging the queue bits. Free pre-slot reads can simulate it. The paid comparison uses separate automatic exits and a synchronized reliable return bit in a reserved source slot. It makes no claim for contention between exits and feedback or for lost signalling.

## Constants when traffic comes first

For the original free observations define
$$
 c_-=\frac{2\sqrt2(1-u)}{3v},\qquad c_+=\frac{\sqrt{\pi/2}(1-u)}v .
$$
Then
$$
 c_- \ \le\ \liminf_{d\to\infty}\sqrt{d\mu}\,(1-Q_d)
 \ \le\ \limsup_{d\to\infty}\sqrt{d\mu}\,(1-Q_d)\ \le\ c_+.           \tag{3}
$$
The argument also works with the two traffic envelopes separately. Existence of $Q_d$ is proved below.

For the converse write $\mathbb E[1-(1-r)^A]=\sum_{n\ge0}r(1-r)^n\Pr(A>n)$. Using (2) and the stationary bound on fills, the limiting loss is at least
$$
 B(d\mu),\qquad B(a)=(1-u)\int_0^\infty e^{-w}(1-av^2w^2/2)_+\,dw .
$$
Here $w=rn$ and $Er\to\infty$. Rescaling gives $\sqrt a B(a)\to c_-$.

For attainment consider the independent stationary comparison stores after sweeping all of them each slot. An empty store whose last fill has age $k$ has mass
$$
 \mu_r rv\,p_k,\qquad
 g_k e_k\le p_k\le g_k,\qquad
 g_k=1-(1-rv)^k,\quad e_k=(1-r(1-v))^k.
$$
Indeed $\mu_r rv$ is the stationary fill flux per epoch. After a fill, require discharge by age $k$ and no later fill by then. Keeping the exit live after the discharge suffices for the second condition. On this age cell the conditional probability of a nonworking route is at most
$$
 (1-u)[1-(1-r)^k]/e_k .
$$
An empty saturated store with working entrance must have a working exit. Entry failure given the fill is independent of the discharge date, and dividing by the lower bound on $p_k$ gives the estimate.

Select the smallest such age across the stores, discarding ages above $1/r$ and breaking ties by label. Independence across stores preserves the conditional bound on a chosen age cell. Write $Z$ for the scaled minimum age capped at one. For $0<w<1$,
$$
 \Pr(Z>w)=\left(1-\mu_r rv\sum_{k=1}^{\lfloor w/r\rfloor}p_k\right)^d .
$$
In the traffic limit the subtracted mass is bounded below by
$F(w)=\mu v\int_0^w(1-e^{-vs})e^{-(1-v)s}\,ds$.
It satisfies $F(w)=\mu v^2w^2/2+O(w^3)$ and $F(w)\ge c w^2$ on $[0,1]$. Hence the limiting upper bound on $\mathbb E Z$ is $\int_0^1 (1-F(w))^d\,dw\sim\sqrt{\pi/(2d\mu v^2)}$ by rescaling and Gaussian domination. The second moment is $O(1/d)$ and the probability of finding no eligible store is $O(e^{-cd})$. The age-cell error is at most $(1-u)rk+O((rk)^2)$ uniformly for $rk\le1$ as $r\to0$. These bounds give the right side of (3).

**Implementing the comparison.** At fixed $d$, probe all stores in $d$ consecutive slots every $L'=\max(\lceil d/b\rceil,\lceil r^{-1/2}\rceil)$ epochs. In ordinary slots apply the same rule using actual pre-slot stores and recorded fills. To see why this works at a uniformly sampled ordinary slot, look back $(M+2)/r$ epochs for fixed $M>1$, rounding up. The startup fraction vanishes. Except with probability at most $d(1-v)e^{-vM+o(1)}$, every exit has been live in the first $M/r$ epochs, clearing both coupled stores. Exclude any two redraws among all bits within $4L'$ epochs of each other in this lookback, and redraws within $4L'$ of the endpoints or age cutoff. This costs $O_d((M+2)rL')$ by counting independent flags, including simultaneous ones.

After a clearing, each constant-mask stretch ends with agreement. A discharge of a resident occurs at the opening sweep and a fill in the comparison occurs in the actual store within $2L'$ epochs by the scan. Thus relevant fill order, eligibility and present occupancies agree, with at most one changed bit at any opening. The selected working route admits immediately from empty. The probe fraction vanishes. Sending $M$ to infinity proves the transfer. The exact leading coefficient for unrestricted adaptive scheduling is open. Testing earlier can move a visible fill earlier, so domination of occupied stores alone gives no ordering of evidence ages.

## Attempts near one

Use the [rate-floor convention](age-log.md). Along $r\to0$, $Er\to\infty$, $d\to\infty$, let $P(1-\varepsilon)$ be the infimum of limiting superior prices with limiting inferior rate at least $1-\varepsilon$. Price divides expected attempts by expected deliveries. Then
$$
 c_-^2\le\liminf_{\varepsilon\downarrow0}\varepsilon^2P(1-\varepsilon)
 \le\limsup_{\varepsilon\downarrow0}\varepsilon^2P(1-\varepsilon)\le c_+^2 .   \tag{4}
$$

Let $f$ be expected failed exits per traffic slot. To remove any dependence on terminal stock, consider fills through epoch $E-K$, where $K=\lceil M/r\rceil$. Each such resident contributes at least $b\sum_{k=1}^{K}(1-rv)^k$ expected failed attempts, counting only later epochs. Different residents' attempts are disjoint. Apply (2) charging the last $K/E$ fraction of dates outright and replacing $N/E$ in the pair count by
$$
 \frac{f rv}{(1-rv)[1-(1-rv)^K]} .
$$
Along a bounded-price subsequence with $f\to f_*$, take the traffic limit and then $M\to\infty$. This gives limiting inferior loss at least $B(f_*)$. Price is at least $2+f$ since each delivery needs two successful attempts. Inverting $B$ gives the lower bound in (4).

Conversely restrict the scan to a fixed number $m$ of routes. A failed exit belongs to an end-of-epoch resident, so $f\le m\mu_r$ by domination. Price is at most $(1+y+f)/y$. For any $\gamma>0$ choose $m=\lceil(c_++\gamma)^2/(\mu\varepsilon^2)\rceil$. The scan bound meets the floor for small $\varepsilon$ after taking traffic first, giving (4) as $\gamma\downarrow0$. With paid readings, taking $m$ of order $\varepsilon^{-2}$ in the three-reading policy gives the same order, including signalling attempts. Its constant is unspecified. By contrast the [common-clock price](age-log.md) grows logarithmically near its lower ceiling $u$. Both results depend on unlimited automatic retries.

**Premium over current masks at a common floor.** For the same fixed $r,d,E$, grant current masks before every decision, allow silence and keep the two-hop accounting. Use a route with both links live whenever one exists, and otherwise idle. No packet remains in a relay. This delivers $1-(1-uv)^d$ per slot in expectation at exactly two attempts per delivery. No policy can spend fewer because both hops must succeed. Thus whenever $(1-uv)^d\le\varepsilon$, the optimum with free current masks at the floor $1-\varepsilon$ is exactly two. In the regime of (4), subtracting two leaves the same two constants and the same $\Theta(\varepsilon^{-2})$ order for the **premium**. The order also holds for the specified paid readings. This argument needs independent private routes, free mask information for the comparison and idle permission. It does not bound the premium on shared relays.

## Why the fixed-graph traffic limit exists

This step is independent of the order estimates. At fixed $d$ count opportunities, meaning selections with both links live. The [constant-stretch bound](age-series.md) changes the normalized value by $O_d(r+1/E)$ uniformly over policies. Let $V_r(N)$ be the optimal mean opportunity in $N$ epochs starting with all bits known live and all queues empty.

**Entering a block.** In any block wait conceptually for the first all-live epoch. Its expected waiting time is $O_d(1/r)$ from any state, by checking every $\lceil1/r\rceil$ epochs with a uniform positive chance of success. After its first sweep every store is empty. Starting all-live, the controller can simulate the pre-existing queues and history for that first sweep, and future bits depend only on the current ones. Thus the remaining expected total opportunities are at most $bN V_r(N)$ by extending a shorter block with idles. Partitioning traffic into blocks gives the upper bound
$$
 V_r(N)+O_d((rN)^{-1}+N/E).
$$

Conversely fix $0<\delta<1$. Idle for $\lceil 1/r\rceil$ epochs, then test each route once in its own epoch and wait a further $\lceil\delta/r\rceil$ epochs with no offers. Accept if each test visibly filled an empty store and every such resident has visibly discharged by the end. This has probability bounded below independently of the past for small $r$ at fixed $\delta,d$. It suffices that all exits were live midway through the idle interval, all entrances live and exits dead by the scan, no redraw occurred during scanning, and all exits recovered in the wait. Repeat until acceptance. At the next decision all queues are empty and with conditional probability $1-O_d(\delta+r)$ all bits are live. Here condition on the history before the successful trial and the acceptance event, ignoring finer observations. Each entrance was read live at the test and each exit at its first discharge. Acceptance imposes no restriction on that entrance after the test or that exit after discharge, since there are no further offers on its route in the trial.

Run an $N$-epoch policy for the all-live start after each acceptance, ignoring prior history. Expected waiting is at most $C_{d,\delta}/r$ epochs per block. At most $1+E/N$ waits begin, and one interrupted data block costs at most $N/E$. More precisely sum the conditional full rewards over data blocks whose starts precede the horizon and subtract that possible truncation. For $N\le E$ this gives a lower bound
$$
 V_r(N)-O_d(\delta+r)-O(C_{d,\delta}/(rN)+N/E).
$$

**Changing the mesh.** For fixed $T>1$ take $N=\lceil T/r\rceil$. For a finer clock $s\downarrow0$, group $a$ epochs so $as\to-\log(1-r)$. At group starts the bits have redraw probability $r'=1-(1-s)^a\to r$. We prove the comparison
$$
 \liminf_{s\downarrow0} V_s(aN)\ \ge\ V_r(N)-O_d((T+1)\sqrt r).       \tag{5}
$$

Execute a coarse policy in the first epoch of each group, repeating its realized $b$ actions throughout the rest of the group. Ignore intervening readings and retain the virtual queues just after the first epoch. During each decision epoch use the following correction on every sweep. When the virtual pre-slot store is empty but the physical one is full and the route is unoffered, keep the virtual store empty. Otherwise take the physical post-sweep reading as the virtual update. All these readings are available by the next decision.

Compare with the true coarse trajectory on the sampled bits. Put $J=\lceil r^{-1/2}\rceil$ and exclude two events.

1. Some route has two redraws, counting both bits, within $(J+1)a$ fine boundaries of one another. Counting ordered pairs costs $O_d(Na(J+1)a s^2)$.
2. In the true coarse trajectory a route is offered in a group, ends its decision epoch empty and has no further offer for the next $J$ groups (truncate at the horizon), yet has a redraw during that group's repeats. This costs at most $2d(1+N/J)as$. Indeed, conditional on the history through the decision epoch, the tape and all other route paths, the next use of this empty route in the true trajectory is determined independently of its future bits. It remains empty until offered. The possible long gaps number at most $1+N/J$ per route on each trajectory.

Outside these events the correction reproduces every coarse reading by induction. A virtual resident lost during repeats must still face a live exit at the next decision, by the first exclusion, so the first sweep agrees. An extra physical resident can first arise only by repeating an offer after a redraw, with the route ending the original word empty. While unoffered its virtual state stays empty. At its next use, if any, the filling bits are still present by both exclusions. Both updates then give full. These statements also cover a mismatch persisting across several groups. A group's repeated opportunities differ from those on its sampled bits only if some bit redraws during repeats, costing at most $2das$ in expected fraction. Both excluded probabilities together are $O_d((T+1)\sqrt r)$ as $s\to0$. Finite-horizon expected rewards for the given coarse policy are continuous in $r'$ by finite enumeration. This proves (5).

Apply the upper block bound to any sequence attaining the upper traffic envelope, then the lower block bound on any finer sequence with blocks of length $aN$. For fixed coarse $r,N$, the fine horizon eventually has $aN/E\to0$ and $saN\to-N\log(1-r)\ge T$. Send coarse $r\to0$ at fixed $\delta,T$ using (5), then $T\to\infty$, then $\delta\to0$. The two envelopes coincide.

## Checks and scope

Run [tree_clk.py](../../scripts/experiments/tree_clk.py) with Python 3. It enumerates 15,744 posterior cells on four-epoch, two-slot offer strings at three parameter triples. It checks stationary balance and the age-cell bounds for sixteen ages per triple, three paid calendars with the worst initial store and bit states, and 20,736 short replay cases under the exclusions, including 672 using the correction. An exact decision recursion over 5,918 states for two fair routes at $r=1/2$, $b=2$, $E=4$ finds the occupancy-only optimum $227008363/536870912$ and checks (2) against its fill count. The rate and price estimates, adaptive converse and limit arguments are written proofs.

The [prior comparison](../oracles/age-literature.md) covers Markov channels with observed outcomes and load balancing under a sampling budget. Here a successful admission is invisible exactly when the exit works, and the evidence requires both a trapping event and a recovery. No priority claim is made.

## Connected nodes

- Uses [How much can queues reveal on many parallel routes?](age-many.md)
- Uses [When do link ages combine along a route?](age-series.md)
- Uses [The queue price near the entrance ceiling](age-log.md)
- Uses [Which parts of the age and feedback results follow from prior work?](../oracles/age-literature.md)
- Enables [Stress tests for delayed feedback and occupancy histories](../oracles/tree-remote.md)
- [Research index](../../INDEX.md)
