---
id: "proof-spare-frontier"
title: "Exact delivery and transmission cost on a circuit with one spare relay"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-spare-side", "proof-spare-demo", "proof-spare-count", "hybrid-spare-silent", "oracle-spare"]
enables: ["proof-spare-held", "proof-spare-biased", "proof-spare-hidden", "causeway-spare", "proof-spare-joint", "proof-multi-four"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/spare_frontier.py", "command": "python scripts/experiments/spare_frontier.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Exact delivery and transmission cost on a circuit with one spare relay

Take $m\ge1$, $d=m+1$ exits, any $m$ matchable. Use the [queue model](matching-queue.md) with a total delivery floor, free changes and no redraw signal. A slot starts with one offer per source and unit relay queues. Sources may wait. Relays cannot turn off retries. The controller knows past commands and queues and may randomize. Fix $b\ge2$ slots per epoch. A fresh mask consists of independent bits with success probability $s\in(0,1)$, $q=1-s$. Let $r\to0$, $Er\to\infty$ with $E$ epochs. For rate $y$ write $\phi$ for failed exits per slot. Optimal policies can be chosen without rejections, giving $t=2y+\phi$ attempts per slot. Price means $t/y$, a ratio of expectations.

**Theorem.** Set $u=s^m$, $h=s^d$, $g=q^d$, $K=(b-1)h-1$. The whole least-cost curve in $(y,\phi)$ coordinates starts at $(0,0)$, passes through
$$
 (sm,qm)
 \quad\text{and ends at}\quad
 \left(sd-h,\ q(m+x_*)\right),\qquad
 w_*=\frac{1-u}{1-qu},\qquad x_*=(1+h)w_* .
$$
It is linear between the latter points **if and only if** $b\le1+s^{-d}$. For longer epochs there are exactly $m$ additional corners, each attainable without being told when the exits changed. Every interior high-rate target then costs strictly less than interpolation between the same two endpoints.

## Compute the corners

For $C_i=\binom mi$, $p_i=C_i q^i s^{m-i}$, put
$$
 a_i=s p_i/C_i,\quad \nu_i=q p_{i-1}/C_i,\quad
 R_m=1/g,\quad R_{i-1}=\frac{(1-a_i)R_i-1}{\nu_i}\quad(i=m,\ldots,2).
$$
When $K>0$, for $j=1,\ldots,m$ in order use
$$
 \tau=1/R_j,\quad x=u\tau+\sum_{i=1}^m p_i\min(1,R_i\tau),\qquad
 y=s(m+x)-(x+K\tau)/b,\qquad \phi=q(m+x).
$$
There is no recurrence step if $m=1$. The $\tau$ values are intrinsic to the exits and do not change with $b$. Longer epochs change the first-slot cost.

## Converse

The [counts](spare-count.md) give $y=s(m+x)-B$, $\phi=q(m+x)$, $x\le L$ and $B\ge h t_0$ in every subsequential limit. Here $x$ is the mean excess of labels tested since the draw over $m$, $B$ the mean missed live tests per slot, and $L$ the probability all $d$ were tested. For $K\le0$ they imply
$$
 B\ge hx/(1+h),\qquad \phi\ge qm+\frac{q(1+h)}{s-qh}(y-sm).
$$
In all regimes $y\le sd-h$, $\phi\ge(q/s)y$. Rejections cannot improve these bounds.

For $K>0$, let $\tau=t_0+e/K$ where $e$ counts excess omissions per epoch after slot one. The [hidden continuation](../hybrid/spare-silent.md) constrains each prefix class, including histories that skipped the entire first slot. In the notation of the counts,
$$
 (1-a_i)t_i\ge D+\nu_i t_{i-1}-e_i/((b-1)C_i),\qquad D=g t_m\le t_0 .
$$
The change from pre-service counts to epoch ends costs $o(1)$ by persistence. The [backward induction](spare-side.md) with silence probability one gives $t_i\le R_i\tau-(\tau-D)/g$ for $i\ge1$. In particular,
$$
 x\le X(\tau)=u\tau+\sum_{i=1}^m p_i\min(1,R_i\tau),\qquad
 bB\ge x+K\tau .
$$
The two inequalities pay for every possible adaptive attempt to avoid repeating a test. No convergence to a stationary control law was assumed.

For $x\ge0$ use the smallest $\tau$ with $X(\tau)\ge x$. The function $X$ is concave with slopes at least $u$, so $s(m+x)-(x+K X^{-1}(x))/b$ is concave with slopes at least $(1-qu)/(bu)>0$. The $R_i$ strictly decrease in $i$ because $a_i+\nu_i\le1-h-g$. The last breakpoint $g$ is below $w_*$ since $1-u\ge q>g$. At $w_*$ the bound reaches capacity. Larger $x$ can only increase failures. This proves every necessary line, and each bend is strict since $K>0$ and each $p_i>0$.

## Attainment

* **Fixed.** Use the same $m$ labels whenever vacant. Silence mixed at startup gives the entire lower segment.
* **Search.** Test all resident labels and fill as many vacant ones as possible up to rank $m$. With no residents prefer the previously tested set. With even one resident, every label is tested. A new draw starting empty reaches all labels exactly when at least one initial test fails, using slot two if necessary. If the opener already tests everyone, completion is automatic. Thus $t_0=w$, $t_i=1$ for $i>0$, where $w$ is the frequency of full openers. On copies this rule tests everyone on opening exactly when all labels are marked with at least one failure. Hence $w=L-A=1-u+(u-h)w$, giving $w=w_*$. There are no excess omissions and $x=L=x_*$. Only the fully marked all-live state misses a live mark on a settled copy, giving $B=h w_*$ in the limit.
* **Cutoff $j$.** In every opener with at most $m$ residents test $m$ labels including those residents. Repeat the last epoch's tested set if it had size $m$. Otherwise omit one previously live label. With $d$ residents all retry automatically. After an $m$-test opener try the last label in slot two if the failure count is between one and $j$ inclusive. Also try it if the previous epoch tested all labels and the opener reproduced exactly the previous, nonempty set of failures. Serve every known working label that fits. The [policy proof](spare-side.md) gives $t_0=D=1/R_j$, $t_i=\min(1,R_i D)$ for $i\ge1$, $x=L$ and $bB=x+KD$. The controller remembers actual tests in the preceding epoch. It never observes true marks.

In these policies the ordered prefix of $m$ tests is always formed on the draw's opening slot, and the final test, if required, happens by slot two. Each label set is implemented by a matching as in the [graph reduction](spare-circuits.md). A single private coin between neighboring policies before traffic fills each segment. Since the minimum attempts curve is convex through the origin, its ratio to rate is nondecreasing. Thus at a **required** positive rate $\rho$ the least price is the interpolated value at $\rho$ divided by $\rho$. The fixed policy suffices below $sm$. For each strict interior floor any vanishing shortfall can be repaired by mixing in a vanishing weight on full search, which has strict slack. At capacity use a limiting floor allowing vanishing shortfall. Above capacity the floor is eventually impossible.

## A concrete separation

On $AB,BC$ or $ABC,ABC$ with fair exits, the endpoints above the base are $(1,1)$ and $(11/8,83/56)$. At ten slots the extra corners are $(475/384,83/64)$ and $(839/640,89/64)$. The three slopes of $\phi$ are $114/91$, $90/71$ and $10/7$. At $5/4$ the least price changes from $107/35$ through nine slots to $1083/355$ at ten. The two cutoff rules with probabilities $117/142$ and $25/142$ attain the latter. The [announced bound](spare-demo.md) is exact here, yet at $6/5$ an announcement saves $1/1820$ attempt per slot. The [independent optimization](../oracles/spare.md) checks this distinction.

Run the [exact calculator](../../scripts/experiments/spare_frontier.py) from the routing directory. Bits in each positive integer give the corresponding source's relay neighbors.

```sh
python scripts/experiments/spare_frontier.py --graph 3 6 --slots 10 --floor 5/4
```

## Connected nodes

- Uses [What a fixed relay tells the competing sources](spare-side.md)
- Uses [Two sources at five quarters, with the flag after slot one](spare-demo.md)
- Uses [What a relay test costs when only one label can be spared](spare-count.md)
- Uses [A hidden redraw can force the last test](../hybrid/spare-silent.md)
- Uses [A hidden redraw changes the first corner of the one-spare boundary](../oracles/spare.md)
- Enables [A short reservation gives the exact price crossing for one spare relay](spare-held.md)
- Enables [Exact price on every bipartite graph with one spare relay](spare-biased.md)
- Enables [Ten slots without a redraw announcement](spare-hidden.md)
- Enables [Why the best use of a spare relay changes at ten slots](../../causeways/spare.md)
- Enables [When one queue policy beats every eligible held policy on both measures](spare-joint.md)
- Enables [When to try the fourth relay](multi-four.md)
- [Research index](../../INDEX.md)
