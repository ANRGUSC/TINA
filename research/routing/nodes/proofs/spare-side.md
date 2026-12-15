---
id: "proof-spare-side"
title: "What a fixed relay tells the competing sources"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-spare-count", "proof-spare-circuits", "hybrid-spare-silent"]
enables: ["proof-spare-frontier", "proof-spare-biased", "anchor-multi", "proof-multi-twin"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/side.py", "command": "python scripts/experiments/side.py", "last_exit_code": 0}]}
extension_hooks: ["H67"]
---

# What a fixed relay tells the competing sources

For a graph with one spare, the usable labels split into one circuit and $f$ coloops as in [the graph reduction](spare-circuits.md). Write $d=m+1$ for the circuit size, so the **circuit** has rank $m$ and the entire graph has rank $m+f$. Assume independent exits of common availability $s$, $q=1-s$, free matching changes and a total delivery floor. The display formulas below use $y$ for circuit deliveries per slot and $\phi$ for circuit failures per slot. Rejections can be deleted, so the circuit costs $2y+\phi$. We take $r\to0$, $Er\to\infty$, with fixed graph and $b\ge2$.

**For fair bits, each coloop halves the chance of missing a redraw.** The transition at $b=1+s^{-d}$ is unaffected, but the price above this epoch length can improve strictly. On $K_{2,3}$ with ten-slot epochs, the improvement in the circuit support $\tfrac{63}{50}y-\phi$ from observing one fair coloop is $63/416000$.

## Exact reduction to an observed process

On any finite horizon $H=bE$, operate every coloop every slot, sending to it whenever vacant. Its post-slot occupancy is precisely its current failure bit, including the first slot of every epoch. Thus the whole vector of coloop bits is available after each opener. Conversely a circuit policy given that vector at those times can simulate any joint policy's coloop queues, even if it originally skipped some labels.

This extra observation comes at no loss at any support $\lambda\mathbb E Y-\mathbb E F$ with $\lambda\ge q/s$. Here $Y$ includes terminal recovery and $F$ counts failed exits. Indeed on a coloop let $R$ be its terminal occupancy and $B_*$ the number of missed tests of marked live labels. The [marked-test identity](matching-queue.md) applies componentwise under joint observation. It gives $\mathbb E F=(q/s)\mathbb E(Y+B_*-R)$, with $\mathbb E Y\le sH+q$ since $\mathbb E R\le q$. Hence the coloop contributes at most
$$
 \lambda(sH+q)-qH,
$$
attained by operating it every slot. Thus the whole graph's optimum equals the circuit optimum given the side observations plus $f$ times this quantity. This part works for biased bits too.

For $s=1/2$ an equivalent signal is an alarm after the opening slot on an independently sampled fraction $1-\eta$ of all redraws, with
$$
 \eta=2^{-f}.
$$
A change in the observed vector is exactly such an alarm. Given the past, a fresh uniform vector equals the previous one with probability $\eta$, independently of the new circuit bits. Conversely generate the initial vector uniformly. Keep it on silence, and on an alarm draw uniformly over all vectors distinct from the previous one. This reproduces the full law, including silent redraws. With $f=0$ there are no alarms. The ideal $\eta=0$ gives a flag after every opener. In what follows the alarm model itself permits arbitrary $s$ and $0\le\eta\le1$. The reduction from actual coloops to this constant silence probability requires fair bits.

## The charge for an undetected continuation

Use the [circuit counts](spare-count.md). Since the latest draw, let $n$ count distinct tested circuit labels and $k$ their failures. Order first tests adaptively with a predetermined tie order before each simultaneous batch. Pad unused labels at an epoch end without observing them. The ordered prefix of $m$ bits at a uniformly sampled epoch end is iid, by deferred decisions, even with side observations. Put
$$
 C_i=\binom mi,\quad p_i=C_i q^i s^{m-i},\quad
 t_i=\Pr(n=d\mid i\text{ failures in the prefix}).
$$
Whether the last test occurs is decided without its bit. Hence
$$
 D=\Pr(n=d,k=d)=q^d t_m,\qquad
 L_i=\Pr(n=d,k=i)=q p_{i-1}t_{i-1}+s p_i t_i\quad (1\le i\le m).
$$
Let $e_i$ be the mean number per epoch of marked live omissions in slots $2,\ldots,b$ on epochs entered from $n=d,k=i$. Let $e$ count all such later omissions beyond the mandatory one when all $d$ are marked live, so $e_i\le e+o(1)$. All displayed limiting inequalities can be read on any convergent subsequence.

The crucial constraint becomes
$$
 \boxed{C_i t_i\ \ge\ C_i D+\eta L_i-\frac{\eta e_i}{b-1}-o(1)}
 \qquad (1\le i\le m),\qquad t_0\ge D-o(1).
$$
To prove it consider a possible draw just before the next opening slot.

* If all $d$ relays have residents they all retry immediately. More generally any full opener tests all $d$ labels on a fresh mask. Every prefix count $i$ then occurs with probability $p_i$. This covers both the all-resident contribution and any full opener from the next case since $p_i\ge\eta p_i/C_i$.
* On entry from $n=d,k=i$ with $1\le i\le m$ and an incomplete opener, freeze the policy seed and run the epoch on a hypothetical copy. Unless it tests all $d$ labels, at least one known live label is absent throughout the last $b-1$ slots. The mean frequency of this exception is at most $e_i/((1-r)(b-1))$ since a true copy has probability $1-r$.
* Otherwise the first $m$ distinct tests on that copy include all $i$ failures, which retry automatically. On a fresh mask they show the identical ordered outcomes with probability $q^i s^{m-i}=p_i/C_i$. With the additional independent probability $\eta$ the alarm is silent. Up to the decision to test the last label the observations then agree exactly, forcing that test as well. If the last label was in an earlier simultaneous batch, the decision already preceded its observation.

For the epoch-end indicator of $n=d$ and prefix count $i$, a copy preserves every occurrence. Thus its mean in epoch $j$ is at least $1-r$ times its previous mean plus $r$ times the fresh contributions just counted. Summing and dividing by $Er p_i$ gives the displayed bound with errors $O(r+1/(Er))$ for fixed parameters. For $i=0$ keep the all-resident contribution alone.

## The price curve with a partial alarm

Write $v=\mathbb E n-m$ at a uniform epoch end, $w=t_0$, $u=s^m$, $h=s^d$, $g=q^d$, $K=(b-1)h-1$. For mean marked live omissions $B$ per slot the [counting bounds](spare-count.md) are unchanged, since alarms arrive after the opener. In the limit,
$$
 y=sm+sv-B,\qquad \phi=q(m+v),\qquad
 bB\ge v+K w+e,\qquad B\ge h w,\qquad
 v\le u w+\sum_{i=1}^m p_i t_i .
$$
When $K\le0$ this gives $B\ge h v/(1+h)$. Full search and the fixed matching attain the resulting line regardless of alarms.

Now let $K>0$ and $\eta>0$. Set
$$
 a_i=\frac{s p_i}{C_i},\qquad \nu_i=\frac{q p_{i-1}}{C_i},\qquad
 R_m=1/g,\qquad
 R_{i-1}=\frac{(1-\eta a_i)R_i-1}{\eta\nu_i}\quad (i=m,\ldots,2).
$$
The $R_i$ strictly increase as $i$ decreases because $a_i+\nu_i=\Pr(\operatorname{Bin}(d,q)=i)/C_i\le1-g-h$. For $\tau=w+e/K$ put $\delta=\tau-D\ge e/K$ in the limit. Backward induction gives the stronger bound
$$
 t_i\le R_i\tau-\delta/g\qquad (1\le i\le m).
$$
It is equality at $m$. At each earlier index insert the preceding bound in $\eta\nu_i t_{i-1}\le(1-\eta a_i)t_i-D+\eta e_i/(C_i(b-1))$. The induction step follows from $1-\eta(a_i+\nu_i)\ge g+h$ and $K/(b-1)<h$. Consequently
$$
 v\le G(\tau)=u\tau+\sum_{i=1}^m p_i\min(1,R_i\tau),
 \qquad y\le sm+(s-1/b)v-K\tau/b .
$$
For $\eta=0$ use $t_m=D/g\le\tau/g$ and $t_i\le1$ for $1\le i<m$. This gives $G(\tau)=u\tau+1-u-p_m+p_m\min(1,\tau/g)$.

The upper bound on $y$ at each $v\ge0$ uses the smallest $\tau\ge0$ with $G(\tau)\ge v$. This boundary is increasing and concave. Indeed $G$ is concave with slopes at least $u$, and the smallest delivery slope is $(s-1/b)-K/(bu)=(1-qu)/(bu)>0$. It ends at full search with $\tau_*=(1-u)/(1-qu)$ and $v_*=(1+h)\tau_*$, where $y=ds-h$ reaches the capacity bound. Greater $v$ only increases failures. Joining the fixed matching $(sm,qm)$ to full search through the intermediate vertices gives the exact boundary. Each intermediate vertex satisfies
$$
 v=G(\tau),\qquad y=sm+(s-1/b)v-K\tau/b,
 \qquad \phi=q(m+v).
$$
For $\eta>0$ use $\tau=1/R_j$ for $j=1,\ldots,m$. For $\eta=0$ use $\tau=0$ and $g$, discarding any duplicate. On the whole graph add $(fs,fq)$ to each pair. The resulting curve gives minimum attempts $2y+\phi$ in total coordinates. Below the base, mix a fixed matching with silence at cost $2+q/s$ per delivery.

## A policy for every vertex

At $\tau=1/R_j$ use trigger counts $1,\ldots,j$. With a perfect alarm use $j=m-1$ at $\tau=0$, and $j=m$ at $\tau=g$. When the last epoch tested only $m$ distinct labels, repeat that set in the opener. Otherwise include all residents and enough previously working labels to give $m$ tests if possible. If all $d$ are occupied they all test automatically. Start with any $m$ labels. When all $d$ were previously tested and there are between one and $m$ residents, leave exactly one known live label out of the opener.

After the opener, if the last label was untested, try it in slot two under either condition.

1. The observed failure count is in the trigger set.
2. The previous epoch tested all $d$ labels, one previously live label was omitted on opening, at least one resident entered, the opening queue vector is unchanged, and the alarm is silent.

Use all known working labels up to rank $m$ while doing this and throughout the remaining slots. The extra test fits because either condition implies at least one failure among the $m$ initial tests. After all $d$ work retain any $m$ for future service. Copy epochs repeat the same true marked state, even if an all-live state drops its last test from the actual schedule. With one through $m$ failures and all labels marked, each copy repeats all tests by condition 2. With $d$ failures all labels retry immediately. With only $m$ marked, a trigger would already have fired on the draw, so the prefix is retained unchanged. In particular, when a sole live label was omitted on opening and all residents retry unsuccessfully, the second condition keeps serving it in the absence of a visible change.

At a redraw all $d$ are tested from an all-resident state. Otherwise the triggers force $t_i=1$ for $1\le i\le j$. Outside the triggers the two contributions in the boxed inequality are exact, since a silent match of the first $m$ observations is necessary and sufficient for the second condition. Also $w=D$ and $e=0$ in the limit. The equalities for $i>j$ give $t_i=R_i D$ down to $t_j=1$ when $\eta>0$, so $D=1/R_j$. With a perfect alarm, $j=m-1$ gives $t_m=D=g t_m$, hence $D=0$. The choice $j=m$ gives $D=g$ for every alarm law. These identities hold on every subsequential limit by the same copy summation, without a stationarity assumption at startup. On settled epochs the omission count per epoch is $b$ in the all-live marked state, one with $n=d$ and $1\le k\le m$, and zero otherwise. Hence $bB=v+K D$ and the points are attained. Randomizing once between adjacent policies fills all segments.

## A strict benefit from the common clock

At $m=2,b=10,s=1/2$, $R_2=8$ and $R_1=28/\eta-4$ for $\eta>0$. The maximizing circuit points for the same support are

| Observation | $y$ | $\phi$ | $\tfrac{63}{50}y-\phi$ |
|---|---:|---:|---:|
| Circuit alone | $475/384$ | $83/64$ | $67/256$ |
| One fair coloop | $5063/4160$ | $529/416$ | $54469/208000$ |
| All redraw flags | $6/5$ | $5/4$ | $131/500$ |

The fixed lane itself contributes $13/100$ with either information pattern. The gain $63/416000$ therefore disproves simple addition of isolated queue-only optima even on the graph with neighborhoods $ABC,ABC,D$. The [exact replay](../../scripts/experiments/side.py) enumerates fresh masks and solves the resulting finite transition equations with rational arithmetic. It checks 125 combinations of circuit rank, epoch length and alarm probability, including the three displayed support maxima.

## Connected nodes

- Uses [What a relay test costs when only one label can be spared](spare-count.md)
- Uses [One spare on a graph](spare-circuits.md)
- Uses [A hidden redraw can force the last test](../hybrid/spare-silent.md)
- Enables [Exact delivery and transmission cost on a circuit with one spare relay](spare-frontier.md)
- Enables [Exact price on every bipartite graph with one spare relay](spare-biased.md)
- Enables [What can one group learn from another group's retries?](../../anchors/multi.md)
- Enables [The value of a third automatic retry on a shared clock](multi-twin.md)
- [Research index](../../INDEX.md)
