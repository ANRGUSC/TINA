---
id: "proof-multi-cross"
title: "A joint advantage before one mean redraw interval on any matching graph"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-multi-limit", "proof-multi-four", "proof-spare-circuits", "proof-matching-queue", "proof-aged-graph", "proof-spare-plateau", "proof-spare-joint"]
enables: ["proof-multi-alarm", "causeway-multi", "proof-multi-mixed", "oracle-multi-audit", "proof-return-delay"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/MultiCross.lean", "theorems": ["Routing.MultiCross.rank", "Routing.MultiCross.deficit", "Routing.MultiCross.retained", "Routing.MultiCross.half", "Routing.MultiCross.plateau", "Routing.MultiCross.coverage", "Routing.MultiCross.held", "Routing.MultiCross.middle", "Routing.MultiCross.restricted", "Routing.MultiCross.search", "Routing.MultiCross.interval"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/multi_cross.py", "command": "python scripts/experiments/multi_cross.py", "last_exit_code": 0}]}
extension_hooks: ["H73"]
---

# A joint advantage before one mean redraw interval on any matching graph

On every finite matching graph with a usable spare relay, a sender watching the queues can beat **both** the fastest held policy in deliveries per slot and the cheapest eligible held policy in attempts per delivery once reports are one mean redraw interval old. This comparison requires a positive floor strictly below the held capacity. For a range of floors determined by the graph, the threshold for both strict gains can be found exactly and is smaller than one.

## The crossing

Use saturated sources, unit relay queues, mandatory retries and free matching changes. A queue sender sees the pre-offer queues every slot and may idle. A held sender has only its commands, private randomness and the history of complete reports with a common age $a\ge1$ epochs. Its latest report in epoch $n$ is the entire mask at $n-a$. It chooses a partial matching each epoch and attempts it in all $b\ge2$ slots, including at full relays. Count recovery of all terminal residents. Both metrics use expected counts. Draw the initial mask, then redraw at each later epoch independently with probability $r$ and copy otherwise. Each joint redraw samples independent live bits of common probability $0<s<1$. Write $q=1-s$. Take $r\to0$, $Er\to\infty$ and $ar\to\alpha$ at fixed graph and $b$. Use stationary monitoring before traffic. For finite scaled age one may instead wait for the first reports at normalized cost $O(a/E)$.

On the $d$ usable relays $U$, write $R(S)$ for the [matching rank](spare-circuits.md) of a set $S$. Let $X$ be a fresh live set and put
$$
 M=R(U)\ge1,\qquad Y=\mathbb E R(X),\qquad D=Y-sM,\qquad C=2+q/s .
$$
Assume $d>M$. Then $D>0$ since a fixed basis already gives $sM$ and a singleton success outside it gives a strict gain. Also $Y<M$ since the empty mask has positive probability. Write $Q(y)$ for the least limiting queue price at rate $y$. The [held capacity](aged-graph.md) and [held price bound](spare-plateau.md) are
$$
 \begin{aligned}
 z&=e^{-\alpha},\qquad \beta=s+qz,\qquad H(\alpha)=sM+zD,\\
 J_s(\alpha)&=\frac q2\left(e^\alpha-1+\int_0^\alpha e^{(1-2s)x}\,dx\right),\\
 P_s(\alpha)&=\frac2s-\frac qs\frac{z}{\beta}\big(1-J_s(\alpha)\big)_+ .
 \end{aligned}
$$
Set $H(\infty)=sM$ and $P_s(\infty)=2/s$. Denote the unique solution of $J_s(\alpha_c)=1$ by $\alpha_c$.

**Theorem.** There is a unique crossing
$$
 Q(H(\alpha_J))=P_s(\alpha_J),\qquad
 \boxed{0<\alpha_J<\min(1,\alpha_c).}
$$
Use the coefficient $\theta$ below, or simply take $\theta=1$ for a weaker guarantee. Define
$$
 B(\alpha)=\beta\max\left\{sM,\frac{Y}{1+\theta(q/s)(1-e^{-s\alpha})}\right\}.
$$
For every $0<\rho\le B(\alpha_J)$ with $\rho<H(\alpha)$, one queue policy sequence beats every held policy meeting the floor $\rho$ on both metrics by positive limiting margins **if and only if** $\alpha>\alpha_J$. This covers all floors through $s^2M$ since $B(\alpha_J)>s^2M$. At higher floors strictly below $H(\alpha)$, the same sufficient condition holds. The restriction on the floor in the converse ensures an eligible witness for the held price. If $d=M$, both capacities are $sM$ at every age and a strict rate gain is impossible.

The comparison uses the [limiting queue region](multi-limit.md), which is compact and convex. It does not require a formula for its supporting prices. Suppress first-hop rejections, which reveal nothing extra. For deliveries $y$ and failed exits $f$ per slot, attempts per slot are $2y+f$. Their lower boundary $T(y)$ is convex on $[0,Y]$, with capacity $Y$ by live matching and full search. Compactness gives lower semicontinuity, so convexity gives continuity even at the endpoints. By the [basic price theorem](matching-queue.md), $G(y)=T(y)-Cy$ vanishes through $sM$ and is strictly positive above it. For $sM<x<y$,
$$
 G(x)\le\frac{x-sM}{y-sM}G(y)<\frac xyG(y).
$$
Thus $Q(y)=C+G(y)/y$ increases strictly above $sM$. As age increases from zero to infinity, $Q(H)$ decreases from above $C$ to $C$, while $P_s$ rises continuously from $C$ to $2/s$ and stays there. This proves uniqueness.

As in the [one-spare comparison](spare-joint.md), at a strict positive gap $P_s-Q(H)$ choose $y$ just above $H$ and below $Y$ with $Q(y)<P_s$. Both margins persist at sufficiently large finite horizons by convergence and the uniform held bounds. Conversely beating the attainable held capacity by a fixed margin forces every subsequential limiting queue rate strictly above $H$. Its price exceeds $Q(H)$, so a held witness attaining $P_s\le Q(H)$ rules out both gains. The witness and the strict upper bounds on the crossing age follow next.

## How much service can the held witness supply?

In the [reservation policy](spare-plateau.md) protect the labels used in the preceding $a-1$ epochs. Extend the protected independent set to a basis of its union with the reported live set $X$, then idle the protected dead labels $F$. This gives $R(X\cup F)-|F|$ live uses. To bound the service loss define, for $i\notin X$,
$$
 \ell_i(X)=\max_{\substack{i\in I\subseteq U\setminus X\\R(I)=|I|}}
 \frac{R(X)+|I|-R(X\cup I)}{|I|},\qquad
 \theta=\max_i\mathbb E[\ell_i(X)\mid i\notin X].
$$
The loss is at most $\sum_{i\in F}\ell_i(X)$ by using $I=F$ for each such $i$. Each charge lies in $[0,1]$ and vanishes at the empty mask, so $\theta<1$.

Conditional on $i\in F$, all other reported bits have their original product law. Indeed split by the last use of $i$, say $j$ epochs ago. This event requires that use followed by $j$ dead reports on $i$, since a protected live label is always reused. The first dead report forces a redraw. Conditional on the draw dates and the subsequent bits of $i$, the other bits of the latest draw are still fresh. Thus mean loss is at most $\theta$ times the mean number reserved dead.

With $u=1-rs$, the conditional probability of those $j$ failures given use is $rq u^{j-1}$. Summing over $1\le j\le a-1$ gives mean dead reservations at most $(q/s)(1-u^{a-1})$ times mean uses. This proves the second rate in $B$ after multiplying by the limiting success probability $\beta$. The first rate uses a fixed maximum matching gated by live reports. Both rules attain the held price bound before $\alpha_c$ by the reservation proof. Since $B$ is nonincreasing and $B(\alpha_J)\le\beta(\alpha_J)Y<H(\alpha_J)$, every age through the crossing has the required witness. At equality with the guaranteed floor a vanishing mixture with the faster held witness repairs any finite shortfall.

## A static restriction beats the plateau

Fix a basis $A$. Extend $X\cap A$ to a basis of $X$ by a fixed tie rule. Let $p_i$ be the probability of adding $i\notin A$. Then $p_i\le s$, $\sum p_i=D$ and $\sum_{i\in S}p_i\le R(S)$ for every outside set $S$.

Keep $A$ and independently include each outside label $i$ with probability $p_i/s$ once before traffic. Search this restriction completely. For example, every $\lceil r^{-1/2}\rceil$ epochs test all retained labels in turn, then serve a basis of the working ones until the next search. Automatic retries replace sends to occupied labels. The fraction of slots in searches, incomplete final blocks or blocks with redraws tends to zero. On every other slot all retained failed labels retry. The limiting failure rate is therefore $f_0=q(M+D/s)=qY/s$.

Outside labels are retained and live independently with probabilities $p_i$. To lower-bound their mean rank, start with the empty set. Run 32 rounds, in each round adding each outside label in a fixed order with independent probability $p_i/32$. The final inclusion probabilities are at most $p_i$ by the union bound, independently across labels. Thus their mean rank is a lower bound by coupling.

The closure of a set consists of labels that cannot increase its rank. It has that same rank and can only grow as labels are added. Write $S$ for the set at the end of a round and $L_j$ for mean rank after $j$ rounds. A trial for $i$ adds one rank unit with probability $p_i/32$ times the probability that $i$ lies outside the closure just before its trial. That latter probability is at least the probability of remaining outside at the end. Thus
$$
 32(L_{j+1}-L_j)\ge\mathbb E\sum_{i\notin\operatorname{cl}(S)}p_i
 \ge D-L_{j+1}.
$$
Hence $L_{32}\ge(1-(32/33)^{32})D>5D/8$. Extend the outside live basis to rank $M$ with members of $A$ before looking at their bits. Its size plus the live part of that extension gives
$$
 y_0\ge sM+qL_{32}>sM+\tfrac58 qD>Y/2 .
$$
The last inequality follows from $2sM+qD-Y=s(M-D)>0$. Hence $2+f_0/y_0<2/s$.

At $z=5q/8$ convexity gives $e^{(2q-1)x}\le s e^{-x}+q e^x$. Consequently
$$
 2J_s(-\log z)\le q\big(z^{-1}-1+s(1-z)+q(z^{-1}-1)\big)
 \le 8/5+8q/5-2q^2\le48/25<2 .
$$
Thus $e^{-\alpha_c}<5q/8$, so $y_0>H(\alpha_c)$ and $\alpha_J<\alpha_c$.

## A capacity search with bounded failure cost

The following slot rule uses only queues. Maintain the resident set $K$ and an independent set $A$ of previous successful labels, initially both empty. If a vacant label outside the closure of $A$ exists, append one by fixed order and put $c=1$. Otherwise put $c=0$. Send to the resulting set. After all retries and sends, replace $K$ by the failed labels and $A$ by a basis of the successful tests.

On any constant stretch all tested successes remain in the closure of $A$, and every tested failure remains in $K$. This holds anew after the first slot of **each** fresh mask, even if earlier searches were interrupted. On copies each appended label is therefore untested since the draw. By deferred decisions the conditional mean changes in $(|K|,|A|)$ are $(qc,sc)$. Each such addition increases $|K|+|A|$ by one. After at most $d$ further slots there are no additions and $|A|$ equals the live rank. Unchanged observations need no special action.

At a fresh opener the conditional mean changes satisfy
$$
 \mathbb E\Delta |K|=qc+q|A|-s|K|,\qquad
 \mathbb E\Delta |A|\ge sc+sM-|A|-s(M+1)c .
$$
For $c=0$ the tested set $K\cup A$ spans $U$, so its live part has mean rank at least $sM$. For $c=1$ the bound uses nonnegative final rank.

Let $N$ count additions over all slots. Then $\mathbb E N=O(1+Er)$, so the mean of $c$ at openers tends to zero. The mean pre-opener sizes of $A,K$ differ by $o(1)$ from the service rate and failure rate respectively, since only $O(1+Er)$ slots in expectation are unsettled or have a redraw. Service tends to $Y$. Take a subsequence with $\mathbb E N/(Er)\to n$ and failure rate tending to $f$. Sum the changes, using the independent redraw probability $r$ at openers and absorbing the initial epoch into a bounded endpoint term. Division by $Er$ gives
$$
 0=qn+qY-sf,\qquad 0\ge sn+sM-Y .
$$
Hence $f\le(q/s)(Y+D/s)$. Mixing with a fixed basis gives
$$
 Q(y)-C\le\frac q{s^2}\frac{y-sM}{y},\qquad sM\le y\le Y .
$$

## Why one mean redraw interval suffices

At $\alpha=1$ divide each price premium over $C$ by $(q/s)z/\beta$. The held lower bound in these units is
$$
 W=s(e-1)+\min(1,J_s(1))>1 ,
$$
since $J_s(1)\ge q(e-e^{-1})/2>q$. Also $D\beta/H\le q$ by $D\le qM$.

* For $s\le2/5$, $z=1/e<5q/8$. Mix the static restriction with a fixed basis to reach $H$, using the restriction with probability $zD/(y_0-sM)\le8z/(5q)$. Its scaled premium is at most $(8/(5q)-1)D\beta/H\le3/5+s\le1$.
* For $s\ge2/5$ the capacity search gives scaled premium at most $D\beta/(sH)\le q/s$. This is at most one for $s\ge1/2$. On $[2/5,1/2]$, $J_s(1)\ge qe/2$ and $qe/2<1$, so $W\ge s(e-1)+qe/2\ge7e/10-2/5>3/2\ge q/s$.

This proves $\alpha_J<1$. The rate comparison at age one still requires the floor to be below $H(1)$.

**Longer epochs cannot raise the crossing age.** Run a $b$-slot queue policy in the first $b$ slots of each longer epoch. Append repeats of its largest set of successful first-hop admissions to working exits in any one of those slots. That set is matchable, remains vacant and live, and the failed residents stay full. The extra slots leave the original queues unchanged. On epochs with neither a redraw nor a new admission to a blocked exit, the appended delivery rate is at least the old epoch average and the failure count is constant across slots. Elsewhere the last slot can have more failed residents than earlier slots. Each extra slot then costs at most $d$ failures. There are at most $d$ new blocked admissions per stretch and hence only $O(1+Er)$ exceptional epochs in expectation, so the excess in failures per slot vanishes for fixed lengths. Thus the limiting rate weakly increases at the same failure rate, proving the claim by mixing with silence if needed.

## Four relays, two sources

For fair $K_{2,4}$, $Y=13/8$ and $\theta=11/16$. Given a dead label the charge is zero with no live rivals, $1/2$ with one, and one with two or three. Using the [two-spare boundary](multi-four.md), the following strict brackets give the age of simultaneous improvement. The last column rounds a guaranteed eligible floor down. Every smaller positive floor has the same threshold while strictly feasible.

| Slots | Lower age | Upper age | Floor |
|---:|---:|---:|---:|
| 3 | 0.141375205431 | 0.141375205432 | 1.449 |
| 9 | 0.108415916552 | 0.108415916553 | 1.487 |
| 10 | 0.104401845490 | 0.104401845491 | 1.492 |
| 17 | 0.077423516012 | 0.077423516013 | 1.524 |
| 18 | 0.074668090441 | 0.074668090442 | 1.528 |

The [rational check](../../scripts/experiments/multi_cross.py) uses the adjacent queue vertices at each crossing. It encloses the exponential with a degree-25 Taylor sum and geometric remainder, verifies that $H$ lies on the claimed segment at both ends and checks opposite signs of $P_s-Q(H)$. It also enumerates 26 relay families at four success probabilities. The packet checks cover 74,234 state and mask pairs, including searches interrupted before settling. They test the two rank drifts, the reservation charges and the static construction independently of the tabulated frontiers.

## Formal scope

[MultiCross.lean](../../lean/Sea/MultiCross.lean) checks the arithmetic with positive denominators cleared. The common probability scale is $N$. The symbols $S,Q,Z,B$ represent $s,q,z,\beta$ on this scale. The rates $M,D,H$, the restricted gain $K=y_0-sM$ and the mean additions per draw $U$ share a rate scale.

* `deficit` iterates the round inequality. `retained` checks $8\cdot32^{32}<3\cdot33^{32}$ and passes the five-eighths bound through extension by the fixed basis. `half` verifies the comparison with $Y/2$. `plateau` bounds the quadratic from exponential convexity by $48/25$.
* At age one the scaled premium variables divided by $N$ are in units of $(q/s)z/\beta$. The inputs include $A/N$ representing $e-1$, with $7A>12N$, and the lower bounds on $J/N$ representing $\min(1,J_s(1))$. Theorems `held` and `middle` give the two strict premium bounds. Theorems `rank`, `coverage`, `restricted` and `search` verify the capacity comparison, availability of the restricted mixture and both queue price bounds. Theorem `interval` chooses a strictly cheaper chord at held capacity in every bias range.

The formal statements apply to integer weights satisfying the stated algebraic hypotheses. The graph and probability arguments supplying the inequalities, the estimates on exponentials and integrals, and the real-valued continuity argument that moves the queue rate strictly above held capacity are in the proof above.

## Connected nodes

- Uses [A convergent finite optimization for arbitrary queue histories](multi-limit.md)
- Uses [When to try the fourth relay](multi-four.md)
- Uses [One spare on a graph](spare-circuits.md)
- Uses [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Uses [A graph scaling law for stale reports](aged-graph.md)
- Uses [At a finite report age, stale information stops saving transmissions](spare-plateau.md)
- Uses [When one queue policy beats every eligible held policy on both measures](spare-joint.md)
- Enables [How much can a whole graph gain from being told that interference changed?](multi-alarm.md)
- Enables [Can a retry on one route save attempts on a different route?](../../causeways/multi.md)
- Enables [Which delays actually cost throughput?](multi-mixed.md)
- Enables [Independent replay of the shared and mixed observations](../oracles/multi-audit.md)
- Enables [Adding a relay can more than double the delay needed for a joint win](return-delay.md)
- [Research index](../../INDEX.md)
