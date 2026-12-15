---
id: "proof-tree-rate"
title: "When learning from departures costs a square root"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-age-payoff", "proof-age-receipt", "oracle-tree-literature"]
enables: ["friction-tree-rate", "oracle-tree-remote"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/tree_rate.py", "command": "python scripts/experiments/tree_rate.py", "last_exit_code": 0}]}
extension_hooks: []
---

# When learning from departures costs a square root

**Target 1, rung 7.** For fixed delay and a fixed number of binary routes, the sharp worst-case cost is **linear in the redraw probability** once there are at least three routes. Two binary routes with equal means lose nothing. Delay of order $1/\sqrt r$ brings the square root back even for three binary routes. With unequal packet counts the square root already occurs at delay one, with leading coefficient $1/2$ in the example below.

## Feedback and units

Use the unbuffered [scheduled model](age-payoff.md). In each epoch a remote controller chooses one of $d$ routes, with fresh saturated supply and no switching cost. Its reward is that route's departure count. Each offered packet has one attempt and failures drop. A stationary reward vector $X_t$ copies the previous vector with probability $q=1-r$, otherwise redraws from a known law $\mu$, independently per boundary. The clock is common and hidden. Take $0<r<1$ and integer delay $a\ge1$.

* Reports reveal the full vector through $s=t-a$. Giving this controller the receipts as well changes nothing by replay.
* Receipts reveal the total for each epoch through $s$ and no more. Since the command $I_s$ is known, this is the outcome on the selected route. Neither controller sees queues or has extra acknowledgements. Information is free to isolate its throughput value.

Write $H_a,A_a$ for the two optimal long-run expected rates, in departures per epoch. One can take the limit of optimal finite-horizon averages. With stationary exogenous masks a fresh policy can restart ignoring earlier data, so optimal totals are superadditive. Reports may include pretraffic monitoring, receipts start with traffic. Discarding finitely many startup dates does not change rates. Take this long-run limit at each fixed parameter set before any scaling.

For equal means $p$, let $Y=\mathbb E\max_i X_i$ and $z=q^a$. Given the full mask history through $s$ and the tape, every decision at $t$ is determined and route $i$ scores $(1-z)p+z X_{i,s}$. Thus
$$
 H_a=p+z(Y-p),\qquad H_a-A_a=z g,
 \quad L_s=\max_i X_{i,s}-X_{I_{s+a},s},                       \tag{1}
$$
where $g$ is the minimum limiting average of $\mathbb E L_s$ in the same finite-horizon sense. The error is measured against the mask at the **receipt date**. A test at date $u$ is itself a guess about date $u-a$.

## A sharp bound for binary routes

Let $X_i\in\{0,1\}$ with the same marginal $p$ but arbitrary dependence. For $d\le2$, $g=0$. Repeat the successful test at $s$ or choose the other route on a failure when there is one. For $d\ge3$ put $\beta=d\min_i\mu(e_i)$, where $e_i$ has only route $i$ live. Then
$$
 \boxed{\quad \frac{\beta^2}{48} M\ \le\ g\ \le\ 2M,
 \qquad M=\min\{1,\ r(d+a),\ \sqrt{dr}\}.\quad}             \tag{2}
$$
The order holds uniformly for a uniformly chosen sole live route ($\beta=1$) and for independent Bernoulli$(1/d)$ bits **on each common draw** ($\beta=(1-1/d)^{d-1}\ge e^{-1}$). An arbitrary law may be easier, for instance identical bits.

**Two policies.** At decision $s+a$ repeat the most recent successful test among dates $s-a+1,\ldots,s$. If there is none, take the next label on a cyclic list, advancing only when used for a scan. During a frozen interval any success at $u$ repeats at $u+a$ if the interval lasts, so a success remains available. If there is a live route and none has succeeded yet, earlier successes expire after $a-1$ dates. The next $d$ scan commands, visible another $a$ dates later, must include a success unless one already arrived. Consequently $L_s=0$ if the mask has stayed frozen through the last $2a+d-2$ boundaries, apart from startup.

Alternatively reserve one date for each route every $P\ge d$ epochs, on distinct residues. Else use the most recent success in the last $P$ receipt dates, with arbitrary fallback. A full frozen period contains a test of every route. Hence
$$
 g\le\min\{1-q^{2a+d-2},\ d/P+r(P-1)\}.
$$
For $dr\le1$ take $P=\lceil\sqrt{d/r}\rceil$. For $dr>1$ use $g\le1$. This proves the upper bound.

**Two lower bounds.** Split off mass $\beta$ of a uniform sole live route from each fresh law. If the last redraw was at $s-j$ and used this part, the $j+1$ subsequent tests including the redraw date and the guess cover at most $j+2$ labels. Fix the tape, past, redraw date and follow the sequence of tests on all failures. Every label outside those tests and the final guess is missed. Even adaptive testing therefore gives
$$
 g\ge \frac{\beta}{d}\sum_{j=0}^{d-3}r q^j(d-2-j).             \tag{3}
$$

Long delays can force repeated tests of one label. For $0\le j<m\le a$ write $v=s-j$. All tests $I_v,\ldots,I_s$ are determined by history strictly before $v$ and the tape. With probability at least $\beta q^j$, the old targets $X_{v-a},\ldots,X_{s-a}$ have a single common live label, by taking a singleton at the first date and no redraw through the last. On that event the number of distinct tests is at most
$$
 1+\sum_{u=v}^s L_{u-a}.
$$
Independently, with probability $r q^j\beta$ a new uniform singleton is drawn at $v$ and persists through $s$. The tests and one guess then miss at least the fraction $(d-2-\sum L_{u-a})/d$, allowing negative lower bounds. Sum over disjoint last redraw dates. In the error term drop the old-target event, which only increases the subtracted cost. Averaging in $s$, each shift of the error sequence changes its average by a vanishing boundary term, uniformly in the policy. Thus
$$
 g\ge \frac{\beta^2(d-2)\sum_{j=0}^{m-1} r q^{2j}}
 {d+\beta\sum_{j=0}^{m-1}(j+1) r q^j}.                       \tag{4}
$$

In (3) the decreasing weights give mean coefficient at least $(d-1)/2$. Using $1-e^{-x}\ge\tfrac12\min(1,x)$ gives at least $(\beta/18)\min(1,rd)$. In (4) take $m=\min(a,\lfloor\sqrt{d/r}\rfloor)$. The denominator is at most $2d$, and the sum in the numerator is $(1-q^{2m})/(1+q)\ge\tfrac14\min(1,ra,\sqrt{dr})$. The larger bound is at least half their sum, and $M\le\min(1,rd)+\min(1,ra,\sqrt{dr})$. This gives (2).

## Exact delay-one value with exchangeable routes

Suppose now $a=1$ and the mask law is invariant under permutations. Optionally supply reports of every route at age $b\ge2$, using $b=\infty$ for no reports. Put $k=b-1$ and $N=\sum_i X_i$. In (1) the resulting normalized gap is exactly
$$
 g_b=\sum_{\substack{0\le j<k\\ j\le d-3}} r q^j
 \sum_{h=1}^d \Pr(N=h)\frac{\binom{d-j-2}{h}}{\binom{d}{h}}.  \tag{5}
$$
The all-failure argument now counts $h$-subsets avoiding the tests and the guess. A redraw after the report makes the fresh labels independent of all available reports. This gives the lower bound.

For equality repeat a success. On failure take the trailing run of failures, truncate it to its last $\min(k,d-1)$ attempts if longer and exclude those labels. Choose a remaining reported live label if possible, otherwise any remaining label. For $j<k$ after a redraw the tests on the failure branch and the guess are distinct until the labels run out. A success stays useful throughout the stretch. If there was no redraw since the report, either a live label has already succeeded or every reported live label remains untested in the retained failures. This proves (5) after startup. In particular (3) is exact at delay one for a uniform singleton without reports. The [four-route example](../friction/tree-rate.md) uses (5) to rule out clipping by a fixed extra identification delay.

## A safe route and a double delivery

Use two deterministic commands. One always delivers one packet. The other attempts two distinct packets over one on/off route and delivers zero or two, with fair redraws. Both means are one. If each command uses two physical slots, divide every rate here by two for per-slot units. The report optimum is $H_a=1+q^a/2$. For every fixed $a$,
$$
 H_a-A_a\sim\tfrac12\sqrt r .                                  \tag{6}
$$
The safe command supplies no evidence of a change.

**Exact optimum at delay one.** Write $S_n=(1-q^n)/r$ and
$$
 c=\min_{n\ge1}\frac{n+2-S_n}{n+S_n},\qquad
 A_1=\frac32-\frac c2 .                                       \tag{7}
$$
After observing two, test the variable route again immediately. After zero, leave $n-1$ safe dates before the next test, using a minimizing $n$.

To prove optimality, compare with live control. Every wrong command loses one. Condition at a test on its result, all earlier information and the tape. Until the next test all receipts are deterministic, so the distance $n$ to that test is decided independently of the future state innovations. Take the interval after this test through the next one, including the endpoint. Put $p_n=(1-q^n)/2$, the chance the state changes sign between the endpoints. Write $L$ for expected low-state occupation and $C$ for expected lost deliveries on the interval.

* Starting low, $L=\sum_{j=1}^n(1+q^j)/2$ and $C=n-L+q^n$. The last test replaces a safe choice. Hence $(C+p_n)/(L+p_n)=(n+2-S_n)/(n+S_n)$ and $C-cL\ge-(1-c)p_n$.
* Starting high, $L=\sum_{j=1}^n(1-q^j)/2\ge p_n$ and $C\ge L$ since the safe choices before the last test lose at least the low-state probabilities. Thus $C-cL\ge(1-c)p_n$, with equality at $n=1$.

The signed terms telescope in expectation as $(1-c)$ times the change in the low-state indicator at tests. Grant an initial observation at time zero and force a final test one epoch beyond the horizon, losing at most a bounded endpoint term. Expected low occupation is half the horizon. The proposed rule has equality on all complete intervals, and bounded endpoint lengths at fixed $r$. This proves (7).

Successive fractions in (7) stop decreasing at the first $n$ with $q^{n-1}(1+r(n+1))\le1$, a decreasing left side. Equivalently $S_n-1-(n+1)q^n\ge0$. For $n=\lfloor x/\sqrt r\rfloor$ with fixed $x>0$ the latter difference tends to $x^2/2-2$ by binomial expansion. Hence $n\sqrt r\to2$ at the first minimum and $S_n=n-n(n-1)r/2+o(1)$ gives $c\sim\sqrt r$.

**Longer delay.** Since earlier receipts can simulate later ones, $H_a-A_a\ge(c-1+q^a)/2$. Conversely test every $P$ epochs, otherwise follow the last received test. At a forced test the cutoff error averages $1/2$. Else a mistaken safe guess requires a low-to-high transition since the last periodic test at or before the cutoff, averaging at most $r(P-1)/8$ over all dates. A mistaken risky guess requires a high-to-low transition within $a-1$ steps. Indeed a last high test at $u\le s-a$ would already have prompted another test at $u+a\le s$. Each directed transition has stationary probability $r/4$ per boundary. Thus
$$
 H_a-A_a\le q^a\left(\frac1{2P}+\frac{r(P-1)}8+\frac{r(a-1)}4\right).
$$
Take $P=\lceil2/\sqrt r\rceil$ to prove (6), also for $a=o(1/\sqrt r)$. This realizes the order of the [finite receipt bound](age-receipt.md) on two actions.

## Scope and checks

Unequal binary means change (1). Comparing the conditional scores directly adds at most $(1-z)(\max_i p_i-\min_i p_i)$ to the loss bound from the scanning policy. Thus the fixed-$d,a$ binary upper order remains linear.

For independent clocks on independent single-bit routes of common parameter $p$, (1) still holds and scanning costs at most $z d r(2a+d-2)$ by a union bound. If all bits were dead at $s-1$ and just one redrew to live at $s$, its label is uniform. This gives $g\ge(1-p)^d r p q^{d-1}(d-2)$ for $d\ge3$, sufficient at fixed $p\in(0,1),d,a$. Equations (2)–(5) use the common clock. The safe example has just one random state. These results concern deterministic service given a mask, with neither hidden stores nor within-mask sampling noise. The [two-channel precedent](../oracles/tree-literature.md) covers equal independent on/off channels with selected feedback. No priority claim is made for the scheduling rules.

Run [tree_rate.py](../../scripts/experiments/tree_rate.py) with Python 3. It solves 46 finite decision trees including the no-pretraffic startup terms, checks 67,086 frozen continuations of the scan rule, tests the bounds at 200 parameter choices and checks 372 test intervals against the two inequalities in (7). The finite checks use rational arithmetic. The optimization and scaling arguments above are written proofs.

## Connected nodes

- Uses [An age–capacity theorem for scheduled networks with finite storage](age-payoff.md)
- Uses [Delayed departure counts cap the effective age of every report](age-receipt.md)
- Uses [What CTP, BCP and quickest detection already establish](../oracles/tree-literature.md)
- Enables [A fixed identification delay accounts for combined reports and receipts](../friction/tree-rate.md)
- Enables [Stress tests for delayed feedback and occupancy histories](../oracles/tree-remote.md)
- [Research index](../../INDEX.md)
