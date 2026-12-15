---
id: "proof-age-receipt"
title: "Delayed departure counts cap the effective age of every report"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-age-payoff", "proof-age-series", "oracle-age-robust", "sea-age-cycles"]
enables: ["proof-age-scale", "proof-age-joint", "sea-tree-model", "proof-tree-lag", "proof-tree-fix", "proof-tree-ack", "proof-tree-rate"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_receipt.py", "command": "python scripts/experiments/age_receipt.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Delayed departure counts cap the effective age of every report

**Target 1, rungs 3–4.** A single delayed total per epoch can be worth as much for throughput as seeing every link at the same delay. This holds on a common redraw clock, even when no experiment can distinguish all link masks. With independent clocks it can fail on two unbuffered paths.

## Law and assumptions

Use the [finite scheduled plant](age-payoff.md) with known empty start, a fixed finite command menu, $b$ slots per epoch and no queue reads. Each epoch's reward is its departures divided by $b$, in $[0,K]$. On any fixed mask the cumulative reward of any word changes by at most $B$ when replayed from empty instead of an arbitrary initial state. Include any final drain in the allowance $B/E$ for the rate. The stationary mask copies or redraws from a fixed law $\mu$ with probability $r$ of a redraw per boundary. Within a draw, dependence and structural zeros are allowed.

At decision $t$ the sender has the full report histories through $t-a_i$ on link $i$, including pretraffic monitoring. In addition it knows the **total departures** from each traffic epoch through $t-\ell$, for a positive integer $\ell$. No route identities or flags are needed. Take $r\to0$, $Er\to\infty$, $ra_i\to\alpha_i$ and $r\ell\to\delta$, allowing infinite limits. With $H$ the report-only cycle formula, optimal expected deliveries per traffic slot converge to

$$
 \boxed{H_{\rm ack}(\alpha,\delta)=H((\min\{\alpha_i,\delta\})_i).}
$$

Thus $\delta=0$ gives [live capacity](../oracles/age-robust.md), while any $\delta>0$ leaves the set of zero-age coordinates unchanged. In the latter case exactly the original common-cycle criterion decides strict loss. A report already older than the receipt brings no gain from being shortened just to the receipt delay. The statement concerns throughput. Long-lived retries can matter for price even when their effect on deliveries is bounded.

## The information needed at the cutoff

Let $w_c(x)$ be the frozen mean of simple cycle $c$ at mask $x$ in the joint simulation graph, and $W(x)=(w_c(x))_c$. Write $h=H_r((\min\{a_i,\ell\})_i)$ for the **table** value at finite parameters.

Giving the mask history through $s=t-\ell$ in addition to the reports implements precisely the clipped report history. Given the private tape, replay determines all commands through $t$ and every receipt available by then. Indeed each earlier decision uses a subset of the reports and only receipts from the known part of the mask history. This grants an upper bound even when receipt contents depend on earlier commands.

For choosing a row at $t$, the original reports and **just $W(X_s)$** suffice to achieve the same expected table value $h$. To see this, first condition on $X_s=x$. All earlier data are screened off. For $1\le j\le\ell$ the additional visible coordinates at date $s+j$ are
$$
 J_j=\{i:a_i\le\ell-j\}.
$$
They are nested decreasing, and $x_{J_1}$ is already known from the original reports. Fix a sequence of these visible projections. Let $p$ be its joint probability with no intervening redraw, equal to $(1-r)^\ell$ if it agrees throughout with $x$, zero otherwise. Let $m$ be its joint probability with at least one redraw and $G_c$ the corresponding unnormalized expectation of $w_c(X_t)$. By splitting on the **first** redraw, $m,G_c$ depend on $x$ only through $x_{J_1}$. Before it one checks the visible projections, and from it onward the process is independent of $x$. Thus on a positive-probability history the conditional score is
$$
 \frac{p\,w_c(x)+G_c}{p+m}.
$$
This also covers all $J_j$ empty. Every completion with the same visible projection and payoff vector gives identical scores. One may choose any such completion and run the [history filter](age-payoff.md). The claim is about the conditional **means of the rows**. Conditional laws of the hidden links can still differ.

## Learning the vector with delayed tests

Let $N$ count reachable joint vertices and $D=(N-1)K+2B$. Keep one word for each distinct payoff row. For each nonconstant row repeat its word for a whole number $n_c$ of epochs divisible by its period, with $4B/n_c$ strictly smaller than the least positive gap between its distinct values. Constant rows need no test. Let $P=\sum_c n_c$, counting only tests.

On any frozen mask, the test started at the cycle's own vertex gives the exact row mean. Replaying through empty and then from the physical state costs at most $2B/n_c$ in mean. Rounding to the nearest row value therefore recovers the correct value from any starting state. A complete sequence of tests on one frozen mask recovers $W$, even if two different masks have identical vectors. There are finitely many tests and $P$ is independent of the delays and of $r$.

Here is a finite bound. For $P<L\le E$ and optimum $A$ with the delayed receipts,
$$
 |A-h|\ \le\
 \frac{D+KP}{L}+Kr(2L+P)+K\frac{\ell+P+2L}{E}+\frac BE. \tag{1}
$$

**Upper bound.** Divide traffic into blocks of $L$ epochs. At the last decision of a full block, the clipped report history and tape determine its entire word by replay. Freeze the block at its final mask. An internal redraw costs at most $LK$ for that block and has probability at most $(L-1)r$. Apply the [finite walk bound](../sea/age-cycles.md) with the end posterior to the word from empty and account for arbitrary physical initial state. This bounds the expected reward by $Lh+D+LK(L-1)r$. The posterior is taken before charging the redraw error. The last incomplete block and drain cost at most $(KL+B)/E$ in rate.

**Attainment.** At the start of every block run the $P$ tests, regardless of earlier feedback. For the remaining $L-P$ epochs repeat a cycle selected using only information available at the block's first decision $t$. Use the latest complete test sequence ending at or before $s=t-\ell$. Once available, its end is less than $L$ epochs before $s$. Decode its vector as if it described $X_s$, and apply the cutoff rule above with the actual reports at $t$. Use a fixed fallback on impossible data or before any test results arrive. If $P=0$ the vector is already known.

Except for startup, this decoded choice agrees with the ideal cutoff choice, using the same fixed tie rule, unless there was a redraw from the start of those tests through $s$. The probability is at most $(P+L)r$. No condition on redraws **between $s$ and $t$** is needed. The conditional scoring rule already allows them. For analysis, evaluate the ideal cycle at $X_t$. Its unconditional mean is $h$. On a frozen block repeating it for $L-P$ epochs loses at most $D$ against $(L-P)w_c(X_t)$, including an incomplete period and the unknown post-test state. On a decoding error or a redraw inside the current block charge at most $LK$ instead. Dropping test rewards costs at most $PK$ per block. Blocks starting before $t=\ell+P$ and the last incomplete block together use at most $\ell+P+2L$ epochs. These charges give (1).

For finite $\delta$, choose $L=\lfloor r^{-1/2}\rfloor$ eventually. In particular $\ell/E\to0$. The clipped table converges by the report-only theorem. For $\delta=\infty$ use just the upper argument, independent of startup and $\ell$, and ignore all receipts for the lower bound. The clipped and original scaled ages then agree. Charging a fixed fee per total requested **only during tests** costs at most that fee times $P(1/L+1/E)/b$ per slot.

## Two paths and the clock assumption

On two [disjoint two-link paths](age-series.md) with fair independent bits on each common draw, one path per command and common scaled report age $\alpha$, the rate is
$$
 1/4+(3/16)\exp(-\min\{\alpha,\delta\}).
$$
An occupancy-only sender at $25/72$ beats this exactly when $\min\{\alpha,\delta\}>\log(27/14)$. Thus even arbitrarily old reports cannot give the queues a strict throughput advantage if the receipts arrive soon enough.

**Independent clocks give a strict counterexample.** Take two unbuffered two-link paths, each succeeding only when both links work. Omit all link reports. Every bit has its own independent copy-or-redraw clock of probability $r$ with fair draws. Choose one path per epoch and learn its success $\ell$ epochs later. Suppose $0<\delta<\infty$ and set $z=(1-r)^\ell$.

For an upper bound at this decision alone, give the complete history of **both** path successes through $s=t-\ell$. Compare with knowing every bit through $s$. Put $m=\lfloor 1/(4r)\rfloor$. Consider the event that all four bits were dead at $s-m$ and exactly one of the next $4m$ bit updates redrew, to a live value. Its probability is
$$
 \frac1{16}\,4mr(1-r)^{4m-1}\frac12\ \longrightarrow\ \frac1{32e}.
$$
Give the sender the event indicator, all masks through $s-m$ and even all masks through $s$ off the event. On the event both path outcomes stayed zero, and the single live bit belongs to either path with equal probability. An old live bit now works with probability $(1+z)/2$, an old dead bit with $(1-z)/2$. The informed sender gains $z(1-z)/2$ by choosing the better path over the other. The sender observing path successes guesses wrong half the time. Thus the limiting shortfall from full link reports at delay $\ell$ is at least
$$
 \frac{e^{-\delta}(1-e^{-\delta})}{128e}>0 .
$$
The history gift dominates any adaptive schedule because every receipt is a selected path outcome. With separate clocks a hidden surviving bit can still affect the forecast after another bit redraws.

## Exact checks

Run [age_receipt.py](../../scripts/experiments/age_receipt.py) with Python 3. It enumerates 168 finite instances, including mixed ages, correlated draws, structural zeros, a conflict star, two paths and a shared relay. It checks all conditional row means on merging 116 of 7,980 history cells and compares the optimal value with the separate clipped-age filter. At $r=1/2$, delay two and report ages three, the table values are $19/64$ on two paths and $87/256$ on the shared relay. It also decodes all 38 distinct shared-relay rows from both initial loads on all 16 masks, and checks the independent-clock conditional gap at six finite parameter pairs. These are exact finite tests. The control bounds and limits above are written proofs.

## Connected nodes

- Uses [An age–capacity theorem for scheduled networks with finite storage](age-payoff.md)
- Uses [When do link ages combine along a route?](age-series.md)
- Uses [Which comparisons survive paid signalling, receipts and short runs?](../oracles/age-robust.md)
- Uses [One cycle controls all finite horizons](../sea/age-cycles.md)
- Enables [Growing the route pool changes the delay threshold and the cost of using it](age-scale.md)
- Enables [One queue policy beats both held optima below a mean redraw interval](age-joint.md)
- Enables [The local radio and the two forwarding rules](../sea/tree-model.md)
- Enables [What one noisy acknowledgement buys between two report ages](tree-lag.md)
- Enables [Which delays cost deliveries through finite buffers?](tree-fix.md)
- Enables [The value of delayed path receipts on independent link clocks](tree-ack.md)
- Enables [When learning from departures costs a square root](tree-rate.md)
- [Research index](../../INDEX.md)
