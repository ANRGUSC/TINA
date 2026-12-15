---
id: "proof-tree-fix"
title: "Which delays cost deliveries through finite buffers?"
state: "S7"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["oracle-age-robust", "proof-age-receipt", "oracle-age-literature", "oracle-tree-literature"]
enables: ["oracle-tree-remote"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/tree_fix.py", "command": "python scripts/experiments/tree_fix.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Which delays cost deliveries through finite buffers?

**Target 1, rungs 4–5.** On the fair pair a current report on one exit recovers all live opportunities. It still loses deliveries even when the live controller must hold the same command for the whole epoch. On the conflict star **one total departure count per epoch** recovers the capacity and the minimum price at capacity of reporting every leaf one epoch late. This works at fixed redraw probability $1/2$ on either clock, even without any leaf reports. A small change to the forwarding rule also gives a strict win on both measures against reports aged two epochs.

## Experiment and information

Use the [finite sweep experiment](../oracles/age-robust.md). The remote controller repeats a single command for both slots of an epoch, choosing after the current reports arrive. Slot-live control knows every exit and occupancy and can choose again in slot two. Held-live control has the same information and repeats the command. All offers are saturated, each relay has one place, entrances are reliable, and a fresh on/off mask consists of independent fair exits. With probability $r=1/2$ the whole mask redraws at each boundary on the common clock. On separate clocks each exit redraws independently with this probability. Start with stationary monitoring and empty stores. The pair permits the centre or the other relay. The star permits the centre or both leaves. Subsets including silence are legal.

A slot first attempts every entrance in the command $A$, even if full. Every occupied relay then attempts its exit, including old residents outside $A$. Retries are compulsory without a cap. With live exits $x$ and full set $q$ this gives

$$
 N=A\setminus q,\qquad D=(q\cup A)\cap x,\qquad q'=(q\cup A)\setminus x .
$$

Count $|N|$ deliveries and $|A|+|q\cup A|+|q'|-|q|$ attempts. The inventory difference reserves one final successful drain attempt per resident, so dropping the drain changes the long-run totals by at most a bounded amount. Opportunities $|A\cap x|$ are a separate objective.

Age $h$ means $(0,h)$ or $(0,h,h)$. Reports alone isolate information from dated masks. With receipts, the remote controller also receives the preceding epoch's $D$ by slot and relay before deciding. An aggregate receipt gives only the sum of both exit counts. These observations are free. Neither a tree controller with immediate selected acknowledgements nor a queue sender with paid backlog advertisements enters the comparison. The [local radio](../oracles/tree-literature.md) involves noisy outcomes, capped retries and signalling. Its cost cannot be inferred from these on/off prices.

## A finite state with bounded ages

More generally, take a finite Markov mask, finite commands and inventories, deterministic sweeps given mask, command and inventory, and known initial inventory. Reports reveal every mask coordinate at a fixed bounded age. With $H$ the maximum age, by epoch $t$ the remote controller knows the full mask through $s=t-H$. Replay the executed commands through $s$ to obtain the inventory **after** that epoch. Keep that inventory, the mask at $s$, commands from $s+1$ through $t-1$, and the revealed coordinates and receipts concerning epochs $s+1,\ldots,t$. For $H=0$ keep the current mask and the inventory **before** acting. Before traffic, use empty inventory and a startup indicator.

Indeed the conditional weights of intervening mask paths are products of transition probabilities from $s$, restricted to the recorded coordinates and deterministic receipt outcomes. Previous commands contribute the same policy factors to every compatible path, since the policy observes only the recorded history and has independent randomness. The mask at $s$ screens off older reports. On the next report the earliest intervening mask becomes known, so replaying its whole command advances the boundary. This finite information state yields the expected rewards and transition probabilities of a fully observed finite decision problem. The argument permits separate clocks and path-dependent inventory effects mediated by finite state. Hidden random admissions or unreported outcomes of noisy attempts would require a new replay argument.

The [calculation](../../scripts/experiments/tree_fix.py) merges histories with identical normalized posteriors on $(z,x,q)$, where $z$ consists of last epoch's leaf bits still awaiting reports at age two. It is empty for ages zero and one. This retains all inputs to the next sweep and report. At age one the entire strict past is known, so previous receipts add nothing. For slot-live control both choices are deterministic given the starting state and a pair of commands. Enumerating ordered pairs therefore allows the second choice to depend on the first sweep.

## Exact equality with live control

Let $X$ denote the fully observed pre-command state, $R$ the expected epoch reward and $P_a$ the transition under a command, including a repeated command viewed as a legal slot-live word. Use the live optimal gain $g$ and bias $u$ with nonnegative slacks

$$
 d(X,a)=g(X)-P_a g(X),\qquad
 e(X,a)=g(X)+u(X)-R(X,a)-P_a u(X).
$$

One live stationary policy makes both vanish. For constant gain $d$ vanishes everywhere.

**Test.** Equality of optimal expected long-run averages from the specified initial law holds exactly when a deterministic stationary policy on information states has both properties below.

1. In every reachable information state its action has $d=0$ for every compatible $X$ of positive conditional probability.
2. In every reachable closed recurrent class its action also has $e=0$ for every such $X$.

To see existence of the certificates for either finite control problem, choose a deterministic discounted optimizer along a sequence of discounts tending to one on which that policy is fixed. Such optimizers follow by contraction and maximizing in each state. Its discounted value $(I-\beta P)^{-1}R$ is rational in $\beta$ and grows at most as $(1-\beta)^{-1}$. Compare coefficients of $g/(1-\beta)+u+O(1-\beta)$ in the discounted inequalities. This gives $d\ge0$, then $e\ge0$ when $d=0$, with equalities for the policy. Adding a sufficiently large multiple of $g$ to $u$ gives $e\ge0$ everywhere by finiteness. Telescoping the bias bounds any expected $T$-epoch sum by $T\mathbb E g(X_0)+O(1)$ since expected gain cannot increase. The selected policy attains this up to $O(1)$. Thus stationary optimization suffices even against horizon-dependent policies.

For an information policy average the live inequalities over the compatible states. Expected gain drops by the expected $d$ at each step. Any positive drop at a reachable step persists in the upper bound forever. With no drop, the remaining loss is the long-run mean of $e$, by the same telescoping. Each reachable closed class has positive entrance probability, and each of its states has positive limiting frequency conditional on entering it, in Cesàro average. This proves the test using a stationary optimizer of the information problem for necessity. A single favorable class reachable with positive probability is insufficient. Equivalently prune states lacking an action tight for both slacks on all compatible states and keeping every successor in the surviving set, then require almost sure access to that set using gain-preserving moves. Finite policy enumeration checks both conditions.

**Two closed classes from empty.** In the common age-two pair without receipts choose the leaf if it might be full or if the previous centre was down but its buffer is empty. Otherwise offer to the centre only when down, idling when up. A first leaf command keeps leaf occupancy possible forever because its last exit remains hidden. In the other branch the centre buffer is full exactly after a down epoch. The two branches each have initial probability $1/2$. Always offering to the leaf gives rate $1/2$, while a centre admission occurs only on an up-to-down transition of probability $1/8$ per epoch, giving $1/16$ per slot. The script finds two reachable closed classes of twelve states each.

## Two epochs and the traffic limit

For the common clock the following two-epoch values reproduce the earlier experiment and add the age-two pair. Optimize opportunities separately. Price is total expected attempts divided by expected deliveries at the maximum delivery rate.

| Controller | Opportunities per slot | Deliveries per slot | Price |
|---|---:|---:|---:|
| Pair, slot-live | $3/4$ | $115/128$ | $266/115$ |
| Pair, age one with or without receipts | $3/4$ | $111/128$ | $95/37$ |
| Pair, age two | $3/4$ | $217/256$ | $1117/434$ |
| Pair, age two with receipts | $3/4$ | $111/128$ | $95/37$ |
| Star, slot-live | $9/8$ | $719/512$ | $1738/719$ |
| Star, age two | $33/32$ | $5243/4096$ | $31963/10486$ |
| Star, age two with receipts | $2141/2048$ | $10775/8192$ | $33051/10775$ |

Now let the epoch count grow with $r$ fixed. Write $y$ for optimal deliveries per slot and $c$ for **minimum attempts per slot at that capacity**, so price is $c/y$. Each row uses its own capacity.

| Common clock | Opportunities | $y$ | $c$ | $c/y$ |
|---|---:|---:|---:|---:|
| Pair, slot-live | $3/4$ | $25/32$ | $65/32$ | $13/5$ |
| Pair, held-live | $3/4$ | $285/368$ | $821/368$ | $821/285$ |
| Pair, age one or two, either feedback | $3/4$ | $37/48$ | $101/48$ | $101/37$ |
| Star, slot-live | $9/8$ | $637/544$ | $24095/7616$ | $24095/8918$ |
| Star, held-live | $9/8$ | $817029/704480$ | $2440733/704480$ | $2440733/817029$ |
| Star, age two | $33/32$ | $1733/1600$ | $28923/8000$ | $28923/8665$ |
| Star, age one or age two with receipts | $17/16$ | $1791/1600$ | $6083/1600$ | $6083/1791$ |

| Independent clocks | $y$ | $c$ | $c/y$ |
|---|---:|---:|---:|
| Pair, age one or two, either feedback | $43/56$ | $17/8$ | $119/43$ |
| Star, age two | $182693/169600$ | $121899/33920$ | $609495/182693$ |
| Star, age one or age two with receipts | $48161/43120$ | $165829/43120$ | $165829/48161$ |

The hidden state matters in two ways. On the common pair with a full leaf and an empty, down centre, the unique held-live tight choice is the centre when the leaf is down and the leaf when it is up. Even knowing the occupancy exactly fails to resolve this conflict. Pruning against held-live control at age one leaves $15,12,3,0$ states in succession. Zero opportunity loss on the pair thus fails to guarantee zero delivery loss. The loss already occurs with the same hold duration.

On the common star, a change from a down to an up centre reveals a redraw. Both leaves are then fair independent bits. In the age-one problem the unique delivery-tight choice with all buffers empty is both leaves. With exactly one leaf full and the centre empty it is the centre. Reports aged two epochs can leave both buffer states possible after choosing both leaves in the preceding epoch, even though the current forecast is identical. With age-two reports and receipts the remaining live comparison still fails. Pruning against held-live control leaves $126,23,0$ states.

## What one aggregate receipt buys

The following rules achieve the age-one $y,c$ values on **both clocks**. Granting all past masks bounds every policy with stale leaf reports of any positive ages and receipts determined by past service. It remains to attain that bound.

* **Pair.** Choose the centre if up and the leaf otherwise. No leaf report or service receipt is needed.
* **Star.** Let $q_0$ be the centre occupancy and $n$ the number of full leaves. When the centre is up, choose it exactly if $n>q_0$. When down, choose it exactly if $n=2$, $q_0=0$ and either the clocks are independent or the previous centre was down. Otherwise choose both leaves.

The centre observation determines its occupancy and departures from the previous command and occupancy. Subtract its departures from the total, leaving $L$ leaf departures. When both leaves were chosen each working leaf departed twice, so the new count is $2-L/2$. When the centre was chosen only old leaf residents could depart and the new count is $n-L$. Thus one total suffices. The code verifies both optimization slacks vanish on every reachable recurrent state of these rules in the age-one model. On the star there are 28 such states with a common clock and 24 with separate clocks. On the common clock aggregate receipts thus add $29/800$ deliveries per slot to the age-two report optimum. The result concerns deliveries and their capacity price. The opportunity column with receipts uses labelled receipts.

**A common floor.** On the common star, when the rule would offer to two already full leaves, instead idle both entrances for the epoch. Their retries continue. The next occupancies are unchanged, and one recovers the new count by $n-L$. This yields $y=1763/1600$ and price $5823/1763$. At the report-only age-two capacity floor these beat both $1733/1600$ and $28923/8665$ respectively. Labelled receipts recover each leaf occupancy separately by removing departures from the union of the prior residents and the commanded set in each sweep. With these receipts a different variant omits any selected full leaf when the centre is empty and exactly one leaf is occupied. It gives $(y,c/y)=(1743/1600,5683/1743)$ on the common clock and $(857/784,31319/9427)$ on separate clocks, again beating both age-two report-only optima. These are feasible witnesses. No minimum below capacity is asserted.

## Reproduction and scope

Run `python scripts/experiments/tree_fix.py` for the [exact JSON calculation](../../scripts/experiments/tree_fix.py). It builds all reachable posteriors, takes two finite backward steps and checks average Bellman inequalities. Integer value iteration suggests policies. Rational elimination solves their gain and bias equations, and every allowed action is checked without tolerance. The scalar calculations require a nonsingular normalized policy system and reject a failed solve. The two-class example is evaluated class by class.

For delivery the checked inequalities are $2y+u\ge R+Pu$ at each state and action, with equality available everywhere. Restrict to equality actions and check the analogous system for negative attempts with gain $-2c$. Every sequence attaining $y$ uses other actions with vanishing expected frequency, since positive delivery slacks have a positive minimum. The bounded second slacks on those exceptional actions then contribute $o(1)$ on average. A selector tight for both attains both bounds by telescoping. This certifies price even when finite-horizon policies approach capacity from below.

The [prior-work discussion](../oracles/age-literature.md) and [two-channel precedent](../oracles/tree-literature.md) distinguish feedback on the selected channel from equal-delay observation of all channels. Finite-state dynamic programming is standard. The claims here concern these finite buffers and retry costs. The [slow-redraw receipt law](age-receipt.md) does not by itself cover fixed clocks. The star calculation supplies one exact fixed-rate case, leaving general lossy links, aggregate identification costs and arbitrary graphs open.

## Connected nodes

- Uses [Which comparisons survive paid signalling, receipts and short runs?](../oracles/age-robust.md)
- Uses [Delayed departure counts cap the effective age of every report](age-receipt.md)
- Uses [Which parts of the age and feedback results follow from prior work?](../oracles/age-literature.md)
- Uses [What CTP, BCP and quickest detection already establish](../oracles/tree-literature.md)
- Enables [Stress tests for delayed feedback and occupancy histories](../oracles/tree-remote.md)
- [Research index](../../INDEX.md)
