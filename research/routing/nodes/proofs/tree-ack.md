---
id: "proof-tree-ack"
title: "The value of delayed path receipts on independent link clocks"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-age-receipt", "proof-age-series", "sea-tree-model", "oracle-age-literature", "proof-tree-lag"]
enables: ["oracle-tree-remote"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/tree_ack.py", "command": "python scripts/experiments/tree_ack.py", "last_exit_code": 0}]}
extension_hooks: []
---

# The value of delayed path receipts on independent link clocks

**Target 1, rungs 3–4 and 7.** On two unbuffered paths, the most recent success of **either** path decides the best forecast given both outcome histories. Sparse tests can recover the winning path. Even with those full histories, the hidden state of a failed path costs throughput. This gives the exact limit in the [independent-clock counterexample](age-receipt.md).

## What the controller sees

In epochs $1,\ldots,E$ a saturated remote controller chooses one of two disjoint paths $A,B$, with free changes. Each path needs two working links to deliver. Each of the four stationary fair bits independently copies with probability $1-r$ and otherwise redraws fair, independently across boundaries, $0<r<1$. Bits hold throughout each epoch. This is the [unbuffered on/off case](age-series.md) of lossy service.

At decision $t$ the controller receives the **selected** path's binary outcome from $s=t-\ell$ if $s\ge1$, for integer $\ell\ge1$. It has its previous receipts, commands and independent private randomness. There are no link acknowledgements, queue reads, redraw flags or other reports. Compare with granting either both path outcomes or all four bits through $s$, including stationary pretraffic history. Both grants include all the original feedback by replay.

One end-to-end attempt consumes one opportunity, with a drop on failure, no retry and no drain. Count mean deliveries per opportunity. Repeating the same command for $b$ fresh packets in $b$ slots gives the same rate per slot. Tests consume ordinary opportunities, and receipts and comparator reports are free. No queue sender enters the comparison. These units do not give a price per hop on the [local radio](../sea/tree-model.md).

Write $A_E$ for optimal expected rate with selected receipts and $G,F$ for the two enlarged optima, respectively. Put
$$
 q=r/2,\qquad a=1-q,\qquad z=(1-r)^\ell,\qquad
 d=\frac{1-2q}{4-5q+2q^2}.
$$
Then at fixed parameters
$$
 A_E\le G=F-\frac{(1-d)z(1-z)}{16},\qquad
 F=\frac14+\frac{3z}{16}.                                      \tag{1}
$$
Let $r\to0$, $Er\to\infty$, $r\ell\to\delta$ and $Z=e^{-\delta}$. Then
$$
 \boxed{\lim A_E=\frac14+\frac{9Z+3Z^2}{64}},\qquad
 \lim(F-A_E)=\frac{3Z(1-Z)}{64}.                               \tag{2}
$$
At zero delay on this scale the value is $7/16$, and at infinite delay it is $1/4$. For $0<\delta<\infty$ the remaining gap $G-A_E$ has order $\sqrt r+1/(Er)$. The square-root cost is relative to both **path** histories. Relative to equally delayed **links** a positive gap survives.

## How long has a path been down?

Let $N$ count its working links at $s$. Each bit flips with probability $q$. Conditional on $N=0,1,2$ respectively, path success at $t$ has probabilities
$$
 f_0=(1-z)^2/4,\qquad f_1=(1-z^2)/4,\qquad f_2=(1+z)^2/4.
$$
In particular $f_1-f_0=z(1-z)/2$ and $f_2-f_1=g=z(1+z)/2$. A success fixes the count at two at that date. Given that the most recent success was $j\ge1$ epochs ago, the weights on $0,1$ are proportional to
$$
 (q^2,2aq)\,Q^{j-1},\qquad
 Q=\begin{pmatrix}a^2&2aq\\aq&a^2+q^2\end{pmatrix}.
$$
Indeed $Q$ omits every transition back to success, including during short recoveries. Earlier observations are screened off by the known two live links. There is almost surely a past success since every mask can reach it with positive probability in one step.

Let $p_j$ be the normalized second weight. The score after $j$ failures is $f_0+(f_1-f_0)p_j$. It decreases strictly with $j$. First
$$
 p_1-p_2=\frac{4q(a^2-q^2)}{(q+2a)(2a^2+3aq+4q^2)}>0 .
$$
The map taking $p$ to the second coordinate of $(1-p,p)Q$ after normalization has derivative $\det Q$ divided by the squared normalizing mass. Thus the derivative is at least $D=\det Q=a^2(a-q)>0$. This proves the ordering by iteration.

The two paths filter independently. The most recent success wins, including a success exactly at $s$, with either choice on simultaneous successes. Both grants are exogenous, so maximizing every conditional mean attains the corresponding optimum. Given both histories and the private tape, replay determines the actual decision by induction. Define its shortfall as the larger conditional score minus the chosen score. This random variable is nonnegative and its expectation equals $G$ minus the expected delivery at this decision. Below we bound this variable on events defined by hidden bits, keeping the scores conditional on the two histories alone.

## Computing the stationary maximum

With full link reports the larger count wins. The maximum of two independent counts with law $(1,2,1)/4$ has masses $(1,8,7)/16$. Averaging $f_i$ gives $F$ in (1).

With both path histories the only possible loss against the full bits occurs for counts $(0,1)$ or $(1,0)$, of total probability $1/4$. To decide which path succeeded last, run the clock backwards until the first success of either path. The stationary four-bit kernel is symmetric, so this uses the original transitions. Assign simultaneous hits a fair tie. From $(0,1)$ let $d$ be the probability the second path wins minus the probability the first wins. From $(1,0)$ the difference is $-d$, and from equal counts it is zero by symmetry. The first reverse step therefore gives
$$
 d=(aq-q^2)+(Q_{00}Q_{11}-Q_{01}Q_{10})d .
$$
The first term is the difference in one-step hit probabilities, the second the contribution when neither hits. Solving gives the displayed $d$. The worse path is chosen with probability $(1-d)/2$ on the mixed counts. Multiplying by their mass and $f_1-f_0$ proves (1). Using only the two outcomes at $s$ would replace $d$ by zero.

## One scan interval suffices

Fix integer $L\ge2$. In the first two epochs of each period of $L$, try $A$ and $B$ respectively. Otherwise use the path of the latest successful **test** reported so far, defaulting to $A$. Then
$$
 0\le G-A_E\le z\left[
 \frac2L+2r(L-1)+\frac{\ell+L+1+4/r}{E}\right].               \tag{3}
$$

To see this, fix a decision with cutoff $s$. Let $h\le s$ be the last epoch when at least one path worked. If $h\ge L$ and no bit flipped in the $L-1$ transitions from $h-L+1$ through $h$, the tests in that interval see both paths exactly as at $h$. No test after $h$ through $s$ succeeds. Hence outside a forced test the choice maximizes the two-history forecast. This argument allows arbitrarily many missed outages and recoveries earlier. Only a short stretch immediately **before the last success** can spoil the ranking.

The reverse search stops at $h$ based only on masks from $s$ down to $h$. Conditional on those masks and this stop, the preceding transitions have the usual reverse law from the mask at $h$. The chance of any flip there is at most $4q(L-1)$. The search depth $s-h$ has mean at most $4/r$. In fact, waiting backwards for path $A$ alone from counts $0,1$ has means
$$
 (I-Q)^{-1}{\bf1}=\left(2/q,\ (3-2q)/(2aq)\right)^{\mathsf T}.
$$
By stationarity and the integer tail sum, summing $\Pr(h<L)$ over decisions costs at most $\ell+L-1+4/r$. Forced tests cost at most $2\lceil E/L\rceil$ decisions. The difference between any two conditional scores is at most $f_2-f_0=z$, proving (3).

For finite $\delta$ take $L=\lceil r^{-1/2}\rceil$. Then (3) vanishes and $d\to1/4$, proving (2). For infinite $\delta$ the fixed path earns $1/4$ and even $F$ tends to that value.

## Why the square-root cost is necessary

Fix $1\le L\le\ell$ for this lower bound and put $m=\lceil\ell/2\rceil$. Define
$$
 c=(f_1-f_0)(p_m-p_{\ell+1}),\quad
 k=2mq\,a^{4\ell-1}\min\{c,gLq/a\},\quad
 b_0=a^{4(L-1)}/8 .
$$
The finite lower bound is
$$
 G-A_E\ \ge\
 \frac{(E-2\ell-L+1)_+}{E}\frac{b_0 k}{1+Lk/g}.                \tag{4}
$$

Let $R_j$ be the expected conditional shortfall at decision $j$. For $t\ge 2\ell+L$ put $s=t-\ell$, $u=s-\ell$ and $W=\{s-L+1,\ldots,s\}$. Consider the event of counts $(2,1)$ at $u-L+1$ with no flips through $u$. Its probability is $b_0$. The two-history comparator prefers $A$ by at least $g$ at every decision in $W$, since the corresponding cutoffs lie in that old interval. The probability of this event **and** any choice of $B$ in $W$ is at most $\sum_{j\in W}R_j/g$.

Condition on the tape and all masks through $u$. These fix every command in $W$. On the event above with only $A$ chosen there, consider the following continuations over the $\ell$ transitions from $u$ to $s$.

* There is exactly one flip among the $A$ bits, at a date $s-j+1$ for $1\le j\le m$. The $B$ bits stay fixed. This has probability $2mq\,a^{4\ell-1}$. At cutoff $s$, $A$ has failure age $j$, while $B$ has age at least $\ell+1$. Choosing $B$ costs at least $c$.
* Keep the same $A$ trajectory, but let the dead $B$ bit flip once at a date in $W$. This group has $Lq/a$ times the probability of the first. Choosing $A$ costs at least $g$ because $B$ now works.

For each fixed $A$ trajectory the controller receives identical evidence by $t$. The changed $B$ outcomes occur only in $W$, where it chose $A$. Decisions after $s$ can be replayed from the identical receipts and tape. The combined conditional loss is thus at least $k$. Nonnegativity elsewhere gives
$$
 R_t\ge k\left(b_0-\sum_{j\in W}R_j/g\right).
$$
Sum over these $t$, using each $R_j$ in at most $L$ windows, to obtain (4).

At fixed $r,\ell$, taking $L=1$ gives a strictly positive long-run gap. The long-run optimum exists since concatenating finite policies while ignoring earlier receipts makes $E A_E$ superadditive by stationarity. For the scaled regime $0<\delta<\infty$, take $L=\lceil r^{-1/2}\rceil\le\ell$ eventually. As $r$ tends to zero, $(p_1-p_2)/q\to1$ and $D=1-2r+O(r^2)$. Applying the derivative bound to successive differences gives
$$
 p_m-p_{\ell+1}\ \ge\ (\ell+1-m)D^{\ell-1}(p_1-p_2)
 \ \longrightarrow\ \delta e^{-2\delta}/4
$$
where the limit refers to the lower bound. Hence $c$ stays positive, $2mq\,a^{4\ell-1}\to(\delta/2)e^{-2\delta}$, $b_0\to1/8$ and $k$ has order $\sqrt r$. The denominator in (4) stays bounded. Also the first $\min(E,\ell)$ decisions earn only $1/4$ each in expectation. Their gap alone has order $1/(Er)$ in this regime. Taking the larger of the two lower bounds and using (3) proves the claimed order. This does not settle the common-clock rate question for single-link routes.

## Checks and scope

Run [tree_ack.py](../../scripts/experiments/tree_ack.py) with Python 3. It filters 5,120 binary words retaining both link identities. A separate forward balance calculation on the 16 physical masks checks (1) and periodic scans for 25 rate and lag pairs. An exact decision recursion on the pending commands and all possible selected receipts checks 15 eight-epoch optima. At $r=1/2,\ell=2$, full bits give $19/64$, both histories give $1691/5888$ and the actual eight-epoch optimum from no receipts is $2313953/8388608$. At $Z=1/2$ the scaled value is $85/256$. The limits, optimality argument and order bounds are written proofs.

The [prior comparison](../oracles/age-literature.md) discusses delayed feedback for two independent Markov channels. Here a failed **path** hides two possible counts. Its probability of recovery depends on the duration of failure. No priority claim is made. The [one-step noisy feedback calculation](tree-lag.md) treats a different local observation.

## Connected nodes

- Uses [Delayed departure counts cap the effective age of every report](age-receipt.md)
- Uses [When do link ages combine along a route?](age-series.md)
- Uses [The local radio and the two forwarding rules](../sea/tree-model.md)
- Uses [Which parts of the age and feedback results follow from prior work?](../oracles/age-literature.md)
- Uses [What one noisy acknowledgement buys between two report ages](tree-lag.md)
- Enables [Stress tests for delayed feedback and occupancy histories](../oracles/tree-remote.md)
- [Research index](../../INDEX.md)
