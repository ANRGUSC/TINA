---
id: "proof-age-payoff"
title: "An age–capacity theorem for scheduled networks with finite storage"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 1
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-age-structure", "sea-age-rank", "sea-age-cycles", "sea-age-store"]
enables: ["proof-age-series", "oracle-age-robust", "causeway-age", "proof-age-receipt", "proof-tree-lag", "proof-tree-rate", "direct-tree-hard"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/AgeDecision.lean", "theorems": ["Routing.AgeDecision.split", "Routing.AgeDecision.zero_iff", "Routing.AgeDecision.common", "Routing.AgeDecision.obstruction", "Routing.AgeDecision.hit", "Routing.AgeDecision.sandwich"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/age_payoff.py", "command": "python scripts/experiments/age_payoff.py", "last_exit_code": 0}]}
extension_hooks: ["H81"]
---

# An age–capacity theorem for scheduled networks with finite storage

**Target 1, rungs 1–3 and part of 4.** A single calculation covers simultaneous feasible sets, whole routes and transfers through shared buffers. Replace each fixed action by a short periodic schedule when storage matters. Compute its delivery rate on each possible fixed network. The held optimum is the posterior maximum over that finite table, averaged over report histories. Whether delay costs **anything** requires only the table's maximizers and the support of the fresh network law.

## Assumptions

A stationary mask $X$ on $d$ bits is copied each epoch or redrawn independently from a known law $\mu$ with probability $r$. Correlation and zero probabilities within a draw are allowed. Keep only masks of positive mass. In epoch $t$ the held controller sees all reports $X_i(u)$ at dates $u\le t-a_i$. It remembers its own decisions and independent private coins. There is no other feedback. Include pretraffic monitoring. A command chosen at the epoch boundary specifies service for $b$ slots, for fixed $b$. All commands remain available from every state. Changes at boundaries are free. Live control sees the mask each epoch and uses the same command menu and timing.

For each mask the plant is a finite deterministic state machine with a fixed nonempty finite menu of common commands. One transition earns the epoch's departures divided by $b$, in $[0,K]$. A static payoff table has just one state. Require that, on any **constant** mask and any fixed command word, cumulative reward from any initial state differs from replay from empty by at most $B$, independent of the length. Counting a terminal drain instead of stopping changes the rate by at most $B/E$ if at most $bB$ packets can remain. We use $B$ large enough for both bounds.

**Physical realization.** Use an arbitrary finite directed graph, saturated inputs and finite integer stores, with a single commodity interchangeable at each store. Commands are ordered sequences of attempts, which may include mandatory service. A working attempt injects if there is space, transfers one unit if the tail has stock and the head has space, or drains if occupied. Failures leave stock unchanged. Simultaneous groups with no shared store can be serialized. Arbitrary menu constraints on these schedules are allowed. One valid $B$ is the total number of places.

To see the bound, run identical attempts from empty and from a larger state. Coordinatewise order persists. For a transfer succeeding only in the smaller state the larger head must be full. For one succeeding only in the larger state the smaller tail must be empty. Injections add weakly more to the smaller system and exits drain weakly more from the larger. By conservation, the excess cumulative exits plus the remaining excess stock never exceeds the initial stock difference. This also works for changing masks. It excludes command rules that read hidden queues and then choose arbitrary destinations. See the [coupling and replay lemmas](../sea/age-store.md). It makes no claim for mutually blocking commodities, arbitrary loss mechanisms or delays endogenous to the commands.

## The finite table

Form one simulated copy of the machine for each supported mask, each held **constant**. A vertex is the tuple of copy states. Start all copies empty. Follow each common command in all copies simultaneously, retaining the reachable vertices and recording the vector of rewards on each edge. Let $N$ be the number of vertices. For each simple directed cycle $c$ (including loops), let $w_c(x)$ be its mean reward in copy $x$.

For a posterior $\nu$ define
$$
 V(\nu)=\max_c\sum_x \nu(x)w_c(x),\quad
 H_r=\mathbb E V(\mathcal L(X\mid\text{report history})),\quad
 Y=\sum_x\mu(x)\max_c w_c(x).
$$

An action in a one-state machine is already a cycle. For fixed $\nu$, the optimizing regions are intersections of linear half-spaces. Enumerating the table and evaluating the filter below suffice, without enumerating policies. This can be exponential or worse. The simulated state is used to **design** a word. Running it requires no state reports.

**Theorem.** With $ra_i\to\alpha_i\in[0,\infty]$, $r\to0$ and $Er\to\infty$, the optimal expected held deliveries per slot converge to $H=\lim H_r$ given by the filter below. The live limit is $Y$. For every $1\le L\le E$, the difference between the finite optimum and $H_r$ is at most
$$
 \frac{(N-1)K+2B}{L}+K(L-1)r+K L/E+B/E.                    \tag{1}
$$
The same estimate holds for live control with $Y$. For static rewards without drain the respective values are exact even at finite $r,E$. A sender observing queues may have less information than live control. The formula alone does not assert equality for that sender.

### Proof by freezing whole blocks

Consider a length-$L$ word with the unknown mask held constant. Replay from empty. Its weighted reward is the weight of a walk. Erasing closed subwalks leaves at most $N-1$ edges. Each erased piece averages at most $V(\nu)$ by decomposition into simple cycles. Thus the word scores at most $L V(\nu)+(N-1)K$. Repeating a maximizing cycle from its own vertex gives at least $L V(\nu)-(N-1)K$ by dropping an incomplete final period. Transfer each copy from that vertex to empty, then to any physical initial state. This costs at most $2B$ even if the initial state depends on the mask or the whole history. The [finite walk proof](../sea/age-cycles.md) separates the graph argument from this transfer.

For the upper bound, split the horizon into blocks. At the **end** of a full block, its entire word is determined by the reports through that endpoint and the private tape. Replace the mask throughout by that at the end. On blocks with no internal redraw there is no change. The unconditional expected cost of the replacement is at most $LK(L-1)r$. On the frozen block the actual initial state costs at most $B$ relative to empty replay. Apply the word bound with the end posterior, then average. Stationarity gives $H_r$. Conditioning first on the absence of a redraw would generally change that posterior.

For attainment, use the **start** posterior to choose a maximizing cycle and repeat its letters for $L$ epochs, ignoring intervening reports until the next block. Now freeze at the start and apply the lower estimate. Charge the same redraw error, the last incomplete block and terminal stock to get (1). The proof for live control uses point masses. Take for instance $L=\lfloor r^{-1/2}\rfloor$. With pretraffic monitoring even $E\to\infty$ suffices, by capping this choice at $\lfloor\sqrt E\rfloor$. No rapid within-epoch changes or forecasts of redraw dates are required.

## Computing the law with mixed delays

Start at the oldest report date, when the entire mask is known. Its unconditional law is $\mu$. Move forward between successive distinct report dates, ending at the present. In a gap of length $g$, write $J$ for the coordinates observed up to and including the newer endpoint. Their projection at the older endpoint is a known $v$. The incoming posterior $m$ is supported there. Set
$$
 p_w=\Pr_\mu(X_J=w),\quad \mu_w=\mathcal L_\mu(X\mid X_J=w),\quad
 z=(1-r)^g,\qquad t=(1-r+rp_v)^g.
$$

Use only $w$ with $p_w>0$. Branch on the following observations, multiplying incoming weights.

* With probability $t$ the projection never changes. The outgoing posterior is $[zm+(t-z)\mu_v]/t$ if $t>0$.
* A change at some point and final projection $w$ have probability $(1-z)p_w+(z-t)\mathbf1_{w=v}$. The outgoing posterior is $\mu_w$.

Indeed no redraw retains the old mask with mass $z$. Otherwise the last independent draw, given its projection, supplies the remaining bits independently of the visible history. A changed projection certifies such a draw, even if it later returns. Subtract the quiet mass from the unconditional final projection law. Earlier data before the oldest date are irrelevant by the Markov property. This proves sufficiency for complete histories, including when fresh coordinates are dependent. Summing the posterior maxima weighted by these branch masses gives $H_r$.

At finite scaled ages substitute $z=e^{-(\alpha_{\rm old}-\alpha_{\rm new})}$ and $t=z^{1-p_v}$. Zero gaps do nothing. For an infinite gap take $z=0$ and $t=\mathbf1_{p_v=1}$. The result at its newer end is exactly a fresh mask observed on $J$, regardless of the incoming data. Thus any group of infinite ages can be discarded together without assigning a value to $\infty-\infty$. More explicitly, coupled to a fresh independent start conditional on the same observed initial projection, the only surviving contribution of the old hidden state is the no-redraw mass $z$. The newer projection itself has limiting law $\mu_J$ independently of that initial projection. Vanishing branches have bounded payoffs. The finite tree of updates, or a subsequence of fixed coordinate order in case of ties, proves the limit.

## Exact criterion and the marginal value of a report

Let $C=\{i:\alpha_i=0\}$, $U=C^c$. Write $L(C)=\mathbb E V(\mathcal L(X\mid X_C))$, and $z_*=\max_{i\in U} e^{-\alpha_i}$, using one when $U$ is empty. Then
$$
 \boxed{(1-z_*)[Y-L(C)]\ \le\ Y-H\ \le\ Y-L(C).}             \tag{2}
$$

Use only the latest $C$ reports for the upper bound on loss. The probability that even one of them has been refreshed since its date is $o(1)$. For the lower bound grant all redraw dates and the current $C$. With probability tending to $1-z_*$ there was a redraw strictly after even the youngest stale measurement. No stale measurement then concerns the latest draw. Any reports in that draw repeat part of $C$. Conditional on the dates the latest draw has law $\mu$ independently of all previous draws, so even the enlarged information gives only $L(C)$ in expectation on that event. Else grant live control. This argument applies directly at finite $r$ to the table values with $C=\{i:a_i=0\}$ and survivals $(1-r)^{a_i}$. It does not transfer a strict sign to finite buffered delivery without an error comparison such as (1).

For each supported mask let $O(x)=\arg\max_c w_c(x)$. Equality $H=Y$ holds **if and only if** for each observed $X_C$ the intersection of $O(x)$ over all supported completions is nonempty. This follows from (2) since the expected regret of a common choice is zero precisely when it wins on every positive-mass completion. Randomization cannot evade the condition.

There is also a test independent of the proposed ages. For every group of supported masks with empty common intersection, mark the coordinates that vary in that group. Keep only inclusion-minimal such sets. Full recovery is equivalent to keeping at least one coordinate of **each** marked set current. A missed set lies in one observation cell, and any failing cell itself gives a missed set. Least-cost full recovery is consequently a weighted hitting-set problem. [AgeDecision.lean](../../lean/Sea/AgeDecision.lean) proves the common-choice, obstruction and hitting statements and the cleared arithmetic in (2). The redraw argument is a written proof.

For partial recovery, shorten a delay and couple the two observations on one history. The old information is contained in the new. The exact gain is the expected difference of the two posterior maxima, computable by running the filter twice. It is nonnegative by conditioning, and zero precisely when one old maximizing choice remains optimal on almost every refinement of each old signal. For the limit, use a stationary rate-one Poisson redraw process with the same filter. No draws in a gap of length $g$ has probability $e^{-g}$, and no visible change has probability $e^{-g(1-p_v)}$. Use the underlying histories before compressing the signal, ignoring infinite-age streams. The assertion is for almost every old history and follows by averaging that choice's nonnegative regret under the refinement.

## Three specializations and a control experiment

* In a [hereditary set system](age-structure.md) with full product support, the minimal marked sets are exactly the pairs with a nonzero mixed rank difference. For a matroid these are precisely pairs on a common circuit. With independent fresh bits of common reliability the value collapses to a weighted sum of survivals.
* With one selected path per epoch and no benefit from switching between routes, the payoffs are indicators that every edge of the chosen path works. For two-terminal series–parallel graphs with distinct leaf bits and full joint support, a parallel node with stale edges in two children is decisive. The same test holds when shared relays can reroute under path sweeps, though then the cycle values change.
* The table can detect dependence of higher order. Give positive probability to all four masks on two bits. At $00,01,10$ let the sets of winners be $\{a,b\},\{b,c\},\{c,a\}$, respectively, and at $11$ let all win. Give winners reward one and others zero. No two masks witness failure. All three together do. Under structural zeros even a larger **coordinate** obstruction can be necessary, for instance two complementary masks with distinct winners.

If the held controller instead learns the total departures of each epoch by the next decision, the limiting optimum of this scheduled model becomes $Y$. In each length-$L$ block test every candidate cycle for $\lfloor\sqrt L\rfloor$ epochs by repeating its letters. On a constant mask the measured mean differs from its table value by at most $((N-1)K+2B)/\lfloor\sqrt L\rfloor$. Use a highest measured cycle for the rest. There are finitely many tests, the testing fraction vanishes, and the same redraw bound applies. This needs a signal of achieved service. Acknowledging only the receipt of a command would not suffice.

**Even rank one needs the independence assumption for the weighted sum.** Choose one of three fair bits. Give $00,01,10,11$ on bits one and two probabilities $(9,1,1,9)/20$ and keep bit three independent. With survivals $(1,x,0)$ the value is
$$
 H=3/4+[9x-4\sqrt{x}]_+/200 .
$$
Use the first bit when live and otherwise the third as a fallback. After any visible change of the first bit to a final zero, the second bit scores $1/10$. On silence with a live second report and a dead first report its score is $1/10+9\sqrt{x}/10$, an event of probability $\sqrt{x}/20$. A dead second report cannot improve the fallback. Taking the positive part of the gain gives the formula. At $x=0$ simply use the fallback after a dead first report.

## Reproduction

Run [age_payoff.py](../../scripts/experiments/age_payoff.py) from the research directory. Its default tests compare with complete history enumeration on 81 finite cases, including a correlated law and one with structural zeros. A worked rerouting graph has 11 reachable states. The two minimal obstructions are the pair of input links and the pair of output links. To evaluate a new table use `python scripts/experiments/age_payoff.py --input file.json`, for example with these contents.

```json
{"actions":[[0,1,0,1,0,1,0,1],[0,0,1,1,1,1,2,2]],
 "law":["1/8","1/8","1/8","1/8","1/8","1/8","1/8","1/8"],
 "ages":[1,"1/3","1/4"]}
```

Columns are masks numbered from zero with the first label in the low bit. Entries are nonnegative rationals, with fractions written as strings. In scaled mode `ages` contains **survivals**, so one is current. Supply `"r":"1/3"` and integer delays instead for the finite-clock table. Finite-clock arithmetic is exact. For scaled rational inputs the calculator encloses each quiet probability by rational bisection to `bits` binary places (default 48). Rounding down, clamped at $z$, moves at most $2^{-\mathrm{bits}}$ mass from silence to the changed branch ending at the same projection. The error in the optimal value is bounded by the number of gaps times this mass times the largest payoff, by coupling or the triangle inequality on successive kernels. The two returned bounds include that error and (2). The function `cycles` accepts a deterministic transition function to generate the rows from a buffer model.

## Connected nodes

- Uses [When dated reports determine capacity](age-structure.md)
- Uses [Four ranks witness a strict information loss](../sea/age-rank.md)
- Uses [One cycle controls all finite horizons](../sea/age-cycles.md)
- Uses [Replaying a schedule from different buffer states](../sea/age-store.md)
- Enables [When do link ages combine along a route?](age-series.md)
- Enables [Which comparisons survive paid signalling, receipts and short runs?](../oracles/age-robust.md)
- Enables [When do two stale reports cost a delivery?](../../causeways/age.md)
- Enables [Delayed departure counts cap the effective age of every report](age-receipt.md)
- Enables [What one noisy acknowledgement buys between two report ages](tree-lag.md)
- Enables [When learning from departures costs a square root](tree-rate.md)
- Enables [Which stale reports cost throughput under interference?](../direct/tree-hard.md)
- [Research index](../../INDEX.md)
