---
id: "proof-spare-biased"
title: "Exact price on every bipartite graph with one spare relay"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-spare-frontier", "proof-spare-side", "sea-spare-allocation", "proof-spare-circuits", "hybrid-spare-silent"]
enables: ["oracle-spare-policy", "causeway-spare", "proof-spare-joint"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/spare_frontier.py", "command": "python scripts/experiments/spare_frontier.py", "last_exit_code": 0}]}
extension_hooks: ["H68"]
---

# Exact price on every bipartite graph with one spare relay

Remove isolated relays. Suppose the number of remaining labels is exactly one more than the maximum matching size $M$. Use the [circuit model](spare-frontier.md) with free changes, independent exits of common success probability $s$ on each joint redraw and an aggregate floor. No flags, no side reports. One sender may use **all** past queue observations. No per-source rate is prescribed.

**Theorem.** The limiting minimum cost curve can be computed by maximum matchings, sorting at most $m(f+1)$ numbers and solving scalar linear equations. Here $d=m+1$ is the number of labels whose individual deletion leaves rank $M$ unchanged and $f=M-m$. The basic price $2+(1-s)/s$ extends through $sM$. Capacity is $s(M+1)-s^d$. The segment in between is straight exactly for $b\le1+s^{-d}$. For every longer epoch the optimum lies strictly below the chord at every interior high rate. The algorithm returns a queue policy at each vertex. An initial coin between neighbors suffices everywhere else.

The [graph reduction](spare-circuits.md) gives one circuit and $f$ unconstrained labels called coloops. We call the latter **monitors** because their retries also carry information. By the [support argument](spare-side.md) operate each monitor every slot above the base rate. After the first slot of each epoch, its occupancy gives its current failure bit. This is the most information about those labels any policy could get. At any supporting slope $\lambda\ge q/s$ of failures versus deliveries their contribution to $\lambda y-\phi$ is maximal, with $q=1-s$. Thus it suffices to add $(fs,fq)$ to the circuit frontier with these extra observations. The basic-price bound and the circuit's slopes below justify using just these supports. This permits even a policy that deliberately silences some monitors.

## A constraint for each observed pattern

Use [the count notation](spare-count.md). For the concrete current monitor vector $z$ with $j$ working labels set $\mu_z=s^j q^{f-j}$. Expectations without subscripts in this proof average over these vectors. Write $t_i(z), L_i(z)$ conditional on $z$. Then
$$
 D=g\,\mathbb E t_m,\quad t_0(z)\ge w\ge D,\quad
 L_i(z)=q p_{i-1}t_{i-1}(z)+s p_i t_i(z).
$$
Here $w$ is the unconditional chance of testing every circuit label in the opener. Let $e(z)$ count mean excess omissions after the opener given the **previous** vector $z$. Let $e_i(z)$ count the portion on copies entered with all labels marked and $i$ failed. Shifting by one epoch costs only an endpoint term in the average, so $\mathbb E e(z)=e$.

For $1\le i\le m$, in the limit,
$$
 C_i t_i(z)\ \ge\ C_i D+\mu_z\left(L_i(z)-\frac{e_i(z)}{b-1}\right).
$$
Indeed at a new draw a full opener from any past has the unconditional prefix law, independently of the new vector. This covers entry with $d$ failed and any full opener from the $i$-failure state. For the remaining histories entered with previous vector $z$ and $i$ failures on a fully marked circuit, simulate a copy. Either a live label goes untested throughout, costing $b-1$ extra omissions, or the [indistinguishable continuation](../hybrid/spare-silent.md) forces completion on new circuit bits agreeing on the first $m$ tests. Conditional on the **new** vector being $z$, the probability of the required previous vector is $\mu_z$ because the draw was independent. The probability of the required circuit outcomes is $p_i/C_i$. Full openers already counted from these histories would contribute at least as much. Sum the persistence recurrence for the joint event of vector $z$, completion and prefix count $i$, then divide by $Er\mu_z p_i$. The copy charge needs a factor $1/(1-r)$ before the limit. This proves the inequality. Using the probability of the *number* of working monitors in its place would allow a visible swap of two bits to pass as a silent redraw.

## The optimization for longer epochs

For $K=(b-1)h-1\le0$ the [circuit chord](spare-frontier.md) is exact even with flags, so suppose $K>0$. Set $\tau=\mathbb E t_0+e/K$. The counts give
$$
 x\le\sum_i p_i\mathbb E t_i,\qquad bB\ge x+K\tau.
$$
For $0\le\tau\le g$, the [row repair and allocation proof](../sea/spare-allocation.md) shows that $x$ is at most the optimum $X(\tau)$ below. It pays for deviations from perfect continuation by their extra omissions.
$$
 \begin{aligned}
 X(\tau)&=\max\ \sum_i p_i\mathbb E y_i(z)\\
 y_0(z)&=\tau,\qquad g\,\mathbb E y_m(z)=\tau,\qquad 0\le y_i(z)\le1,\\
 y_i(z)&\ge c_i(z)\tau+\beta_i(z)y_{i-1}(z),\qquad
 c_i=(1-\mu_z a_i)^{-1},\quad \beta_i=\mu_z\nu_i c_i .
 \end{aligned}
$$
Here $a_i=s p_i/C_i,\ \nu_i=q p_{i-1}/C_i$. The $y_i$ are conditional completion probabilities, separate from the delivery coordinate $y$. For $\tau\ge g$ use $X(\tau)=1-u+u\tau$ from the trivial caps, where $u=p_0$.

The value is concave by mixing feasible solutions. It rises at least $u$ per unit of $\tau$ on $[0,g]$. To see this, repeat the repair with the smaller solution as the input, $D$ equal to its parameter, the larger $\tau$ as target and zero omission errors. The update raises row zero and never lowers any other entry. At $g$ all positive rows can be one by $1-\mu_z(a_i+\nu_i)\ge g+h$. The linear extension thus preserves concavity. It follows just as in the circuit proof that the upper bound on rate at excess $x\ge0$,
$$
 s(M+x)-\big(x+K X^{-1}(x)\big)/b,
$$
increases strictly up to the search endpoint. It suffices to attain the bends of $X$ plus the fixed and search points.

## A sorting algorithm and an attaining policy

Use $H_0=1,\ H_i=c_i+\beta_i H_{i-1}$ and $w_m=1,\ w_{i-1}=\beta_i w_i$ in each vector. These weights are unrelated to opener frequency. The least feasible entries before imposing the mean are $H_i\tau$. Induction using the strict slack at $g$ gives $H_i<1/g$. As shown in the allocation proof, fill increments with gains
$$
 R_{zi}=\sum_{k=i}^m p_k/w_k
$$
in descending order up to lengths $\mu_z(d_i-d_{i-1})$, with $d_0=0$ and $d_i=w_i(1-H_i\tau)$. The total to fill is $\tau(1/g-\mathbb E H_m)$. The gains are independent of $\tau$. Each length is positive and strictly decreasing in $\tau$ on $[0,g]$ since $H_i-\beta_i H_{i-1}=c_i>0$ for $i\ge2$ and $H_1>0$. Each cumulative length meets the rising total exactly once, the last at $g$. Between meetings all optimal coordinates may be chosen affine, and each distinct gain crossed reduces the slope strictly because the total rises faster than that cumulative length. At $g$ the last gain is positive and row $m$ has reached one, so the extension to slope $u$ gives another strict bend. In particular $X(g)=1-u+ug$ and $g<w_*$. Joining fixed to search cannot be optimal in the interior.

Group equal gains, including all vectors with the same live count. After each group let $k(z)$ be the number of filled increments in each pattern. Within a pattern these form a prefix because the gains strictly decrease. At that meeting, the maximizing entries satisfy
$$
 y_0=\tau,\qquad y_i=1\ (1\le i\le k(z)),\qquad
 y_i=c_i\tau+\beta_i y_{i-1}\ (i>k(z)).
$$
Compute the unique $\tau$ by solving $\tau=g\mathbb E y_m$ in these affine equations. Its right-hand slope is at most $g\mathbb E H_m<1$. With $x=\sum_i p_i\mathbb E y_i$ the whole-graph vertex is
$$
 (y,\phi)=\big(s(M+x)-(x+K\tau)/b,\ q(M+x)\big).
$$

Use the [circuit cutoff policy](spare-frontier.md) with cutoff $k(z)$ chosen **after** observing the new monitor queues. To repeat a previous complete test outside this cutoff require both the exact nonempty failure set to reappear on the opening circuit tests and the monitor vector to be unchanged. On copies with only $m$ marked, the prefix and vector recur without a trigger. With $d$ marked and a positive failure count the rule tests everyone again, automatically when full. If $d$ are marked live only $m$ need be served per slot. Thus no wasted later omissions arise.

The only full opener is forced by $d$ residents. At a fresh draw, outside the cutoff, completion occurs precisely from that full opener or the matching continuation counted above. The alternatives are disjoint. Every positive trigger forces completion and zero failures never trigger. Consequently the limiting equations are exactly those displayed for $y_i=t_i$, with $\tau=D$ and $e=0$. Every subsequence has the same limit by uniqueness. On settled copies the only omissions are one per fully marked all-live slot and one on opening in each other fully marked state with $1\le i\le m$. This gives $bB=x+K\tau$. Randomization and the interior-floor repair are as in the circuit proof.

## Reproduce a biased example

Use [the calculator](../../scripts/experiments/spare_frontier.py) with neighborhoods $ABC,ABC,D,E$.

```sh
python scripts/experiments/spare_frontier.py --graph 7 7 8 16 --live 2/3 --slots 8 --floor 29/10
```

In order of increasing required rate the intermediate cutoff vectors are $(1,0,0)$, $(1,1,0)$, $(1,1,1)$ and $(2,2,2)$. Positions correspond to zero, one or two working monitors. The first policy probes on one failure when **both monitors failed**. That particular vector is rare on a fresh draw, so seeing it unchanged gives the strongest evidence for a copy. The last policy probes on any positive count. The calculator groups patterns by multiplicity for averaging while retaining the individual probabilities for silence. Its default checks cover 432 parameter combinations.

## Connected nodes

- Uses [Exact delivery and transmission cost on a circuit with one spare relay](spare-frontier.md)
- Uses [What a fixed relay tells the competing sources](spare-side.md)
- Uses [Repairing the rows and allocating the last tests](../sea/spare-allocation.md)
- Uses [One spare on a graph](spare-circuits.md)
- Uses [A hidden redraw can force the last test](../hybrid/spare-silent.md)
- Enables [Replaying the queue schedules on labelled relays](../oracles/spare-policy.md)
- Enables [Why the best use of a spare relay changes at ten slots](../../causeways/spare.md)
- Enables [When one queue policy beats every eligible held policy on both measures](spare-joint.md)
- [Research index](../../INDEX.md)
