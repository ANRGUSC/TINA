---
id: "proof-tree-lag"
title: "What one noisy acknowledgement buys between two report ages"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["anchor-tree", "oracle-tree-literature", "proof-age-receipt", "proof-age-payoff"]
enables: ["friction-tree-lag", "proof-tree-ack", "proof-tree-cross", "oracle-tree-oracle"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/TreeLag.lean", "theorems": ["Routing.TreeLag.equal_signs", "Routing.TreeLag.opposite_signs", "Routing.TreeLag.table_exact", "Routing.TreeLag.high_contrast_iff", "Routing.TreeLag.strict_q", "Routing.TreeLag.table_delivery", "Routing.TreeLag.strict_delivery", "Routing.TreeLag.reversal_margin", "Routing.TreeLag.gap_mono", "Routing.TreeLag.mismatch_bounds", "Routing.TreeLag.feedback_optimal"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/tree_lag.py", "command": "python scripts/experiments/tree_lag.py", "last_exit_code": 0}]}
extension_hooks: ["H88"]
---

# What one noisy acknowledgement buys between two report ages

**Target 3, rung 2.** An [age-only lower bound fails](../friction/tree-lag.md), including on a diamond with paid broadcasts. On symmetric direct links we can still put the **best use of one selected acknowledgement** strictly between ages one and two, calculate the exact value at fixed redraw probability, and bound the additional loss of the tree controller from its decisions. In a range of channel contrasts the latter bound needs only a count from the local trace.

## Three information sets

Use the [local radio](../sea/tree-model.md) with two direct receivers, a source packet arriving every frame, any positive buffer size and any finite positive retry cap. The source always has work. Choose one receiver per frame, so a success is a delivery. Independent stationary signs $X_i(t)\in\{-1,1\}$ on $i=A,B$ are fair at redraws and persist with copy probability $z=1-r\in(0,1)$ per frame. Success probability is $(1+dX_i)/2$ with $0<d<1$. A selected attempt returns $Y=1$ for success, $-1$ for failure. There are no beacons in this direct specialization.

* A **report-only remote controller** observes true signs of both links through frame $t-a$ at decision $t$, including pretraffic reports. It gets no service observations so we can price the information in the reports alone.
* The **augmented remote controller** has age-two reports plus the same immediate selected acknowledgements (ACKs) as the tree controller. In evaluating the next decision it still lacks the previous frame's true signs.
* The **tree controller** has the selected ACKs only. It uses the integer estimates, window, gain and switching rule from the model. We also allow an arbitrary causal rule with those ACKs when finding the best possible use of feedback. A local queue sender on this radio would also hear its own ACKs. No comparison grants free observations of other queues.

For report-only control the [posterior maximum](age-payoff.md) on this one-step reward table is exact. The posterior mean sign is $z^a X_i(t-a)$. The maximum of two independent fair signs has mean $1/2$, so expected deliveries per frame are
$$
 H(a)=\tfrac12+\tfrac d4 z^a .
$$
Independent clocks suffice here by the Markov property, without taking a slow-redraw limit.

## Exact value with one selected ACK and age-two reports

**Theorem.** From frame 1 onward the augmented remote optimum per frame is
$$
 U=\tfrac12+\tfrac{dz}{4}\,q,\qquad
 q=\max\{d,\ z+d(1-z^2)/2\}.
 \tag{1}
$$
It achieves these individual maxima simultaneously. Frame 0 earns $H(2)$ in expectation under its optimal choice. For strictly lossy links, $z<q<1$ and $H(2)<U<H(1)$. The same value as $U$ can be obtained by randomizing between the two report-only experiments, using age one with probability $(q-z)/(1-z)$. Equivalently, interpolate the formula at $1+\log q/\log z$. This is a value comparison for the stated law. The information sets need not agree.

**Proof.** At decision $t$ condition on both signs through $t-2$, all preceding ACKs through $t-2$, private randomness and the choice $i$ made at $t-1$. The choice used no later signals. The independent prior mean signs at $t-1$ are $x=zX_i(t-2)$ and $u=zX_j(t-2)$ for the chosen and unchosen links. Given ACK $y$, their means become
$$
 f_y(x)=\frac{x+dy}{1+dyx},\qquad u,\qquad
 \Pr(Y=y\mid x)=\frac{1+dyx}{2}.
$$
Multiply by $z$ for the forecast at $t$. The best choice uses the larger posterior mean. To compute the average maximum just before this last multiplication, split on the old signs.

* If $x=u$, the expected maximum is $x+d(1-x^2)/2$. Only a success improves on $u$.
* If $x\ne u$, an ACK against the old ordering can reverse it precisely when $d>2z/(1+z^2)$. Below that threshold the maximum averages $z$. At or above the threshold one can stay after success and switch after failure. The average is then $(x+d+u(1-dx))/2=d(1+z^2)/2$.

Each conditional average is independent of which link was probed, even if that choice depended on the past. The two cases have equal probability and the common sign in the first is fair. Their mean is $q/2$. Mapping signs back to success probabilities gives (1). Since the preceding choice cannot affect this one-step upper bound, using the posterior maximizer at every decision attains it. Finally $z+d(1-z^2)/2 < 1$ because even at $d=1$ this expression equals $1-(1-z)^2/2$. This proves strict separation.

Here a receipt of the direct departure count is the ACK. [Clipping the report age](age-receipt.md) from two to one would predict $H(1)$, too high by $dz(1-q)/4$. That earlier law assumes a different clock and limit. At $d=1$ the noisy observation becomes exact on the chosen link and (1) gives $H(1)$, consistent with the two-user on/off precedent of Murugesan, Schniter and Shroff in the [source comparison](../oracles/tree-literature.md).

## What the tree rule loses

For general $d,z$, a replay with hidden signs gives an exact loss identity. Let $I_t$ indicate that the tree chose the smaller of $f_y(x),u$ at $t$, using the actual previous tree attempt in their definition. Its mean delivery probability at $t\ge1$ equals
$$
 U-\frac{dz}{2}\,\mathbb E\big[ |f_y(x)-u| I_t\big].
 \tag{2}
$$
This follows by the same conditioning. The best response to the tree's own previous action still averages $U$. This last property is why the comparison does not require replaying a different policy from its initial state.

For **high contrast** $d\ge 2z/(1+z^2)$, a rule using ACKs alone attains $U=1/2+zd^2/4$ after the first attempt. Stay on success and switch on failure. Let $D_t$ indicate any disagreement with that prescription, including at a posterior tie. Put
$$
 L=\frac{d-z}{1-dz}-z,\qquad M=\frac{d+z}{1+dz}+z,\qquad
 C_N=\sum_{t=1}^{N-1}\mathbb E D_t .
$$
For the tree controller's expected deliveries $T_N$ over $N$ frames,
$$
 \frac{dz}2 L C_N
 \ \le\ \tfrac12+(N-1)U-T_N
 \ \le\ \frac{dz}2 M C_N .
 \tag{3}
$$
Indeed $f_y$ is increasing, so $0\le L\le y(f_y(x)-u)\le M$. At equality in the threshold $L=0$ and ties cost zero. The first ACK-only action earns $1/2$. Thus (3) uses only the expected count of failures followed by staying plus successes followed by switching. This count depends on the whole policy path, including the clearing of data counters on switches. A single observed count estimates its expectation and carries no deterministic guarantee on realized deliveries.

**The smallest window still loses.** Under the retained rule with $W=1$, a success clears the counters. A failure immediately after that success samples 10, which cannot increase the current cost. The next decision stays, for every nonnegative strict margin and gain. Such a success-failure pair has conditional probability at least $((1-d)/2)^2$. For $W\ge2$, at the start of any pair of attempts consider the selected counter after any switch reset. If the next sample is below threshold, a first failure leaves the cost unchanged and forces a disagreement. Otherwise a first success clears the counts and a second failure cannot cause an update, again forcing a disagreement at the following decision. In either case, counting disjoint pairs with a following decision gives
$$
 C_N\ge \lfloor (N-1)/2\rfloor ((1-d)/2)^2 .
$$
This applies also to $W=1$ with retention by the first argument. For strict high contrast the lower bound in (3) is positive per frame in the limit. Even the best ACK-only policy loses $dz(1-d)/4$ per frame to $H(1)$. Shrinking the window cannot close either loss here.

## A two-hop bound with paid messages

Use the diamond with a fixed synchronous broadcast period $P\ge2$ and delay $D_c\ge1$. Each relay spends its entire turn broadcasting on those frames. Offer one packet on every nonbroadcast frame and none otherwise. Set $K=R=1$ so the two ordered data attempts, when needed, finish in the same frame with no carryover. Both entrances have the direct law above. The exit probabilities are $m+\epsilon X'_i$ with $0<m-\epsilon<m+\epsilon<1$, independent fair signs with copy probability $w\in(0,1)$, independent also of the entrances.

On a data frame, true reports at entrance age $a$ and exit age $b$ give the report-only value
$$
 H_2(a,b)=
 \mathbb E\max_i \left(\frac{1+d z^a X_i}{2}\right)
                   (m+\epsilon w^b X'_i)
$$
with independent fair signs in this expectation. Multiply by the fraction of data frames for a rate. This follows by independence and the absence of stored packets. The tree's rate is bounded above by that fraction times $H_2(1,D_c+1)$, even with reverse reception depending on the entrance. Those reports plus independent radio coins can reproduce all observations through the decision. Any relevant exit estimate was sampled **before** relay service at a broadcast no later than $t-D_c$. This replay needs the specified fixed calendar. State-dependent resets could convey extra timing information.

For a quantitative **two-sided** bound take independent constant reverse reception probabilities, so beacon arrivals reveal no additional entrance state. Keep the relay costs and their actual updates. Let $s_0<\cdots<s_{n-1}$ be the $n\ge1$ data frames, $k_j=s_j-s_{j-1}$, and $D_{s_j}$ compare consecutive data choices using the prior entrance ACK. Define
$$
 B_n=\frac n2+\frac{d^2}{4}\sum_{j=1}^{n-1}z^{k_j},
 \qquad C=\sum_{j=1}^{n-1}z^{k_j}\mathbb E D_{s_j}.
$$
At high contrast the tree's expected **end-to-end count** $T$ satisfies
$$
 m(B_n-d M C/2)-n\epsilon w^{D_c+1}
 \ \le T\le\
 m(B_n-d L C/2)+n\epsilon w^{D_c+1}.
 \tag{4}
$$

For the entrance count, repeat the argument at the preceding data date $s=s_{j-1}$. Give the earlier entrance signs through $s-1$ and the independent exit and control tapes. Conditional on the entrance ACK at $s$, subsequent broadcasts up to $s_j$ add no new evidence about the entrance signs. Relay activity over the gap can be reconstructed using that ACK and the supplied tapes. The forecast multiplier is now $z^{k_j}$. This proves the entrance bound with $B_n,C$. Separately, for the exit error, condition only on exit signs through $s_j-D_c-1$ and the independent entrance history and radio randomness needed to determine the choice. The chosen exit probability has conditional mean within $\epsilon w^{D_c+1}$ of $m$. Its current trial is fresh. Multiplying by the selected entrance success probability, at most one, and summing proves (4). The two conditioning arguments serve different purposes.

The dependence on the broadcast period is through the gaps, data fraction and choices. The estimate could be sharpened using the actual last potential report date. With reciprocal informative beacons the second bound needs a new entrance filter. With retries leaving packets at relays the one-step product itself needs replacement. Neither extension follows from (4).

## Exact checks

Run [tree_lag.py](../../scripts/experiments/tree_lag.py) with Python 3. It checks the two possible probes conditional on every old state over 83 parameter cases. At $d=4/5,z=1/4$ it finds
$$
 H(2)=41/80 < U=27/50 < H(1)=11/20,\qquad
 (dz/2)[L,M]=[7/160,9/80].
$$
It enumerates 3,616 weighted histories through the [packet simulator](../../scripts/experiments/tree_sim.py), checking exact probabilities and the bounds. Direct runs use seven frames and cap 30. Five-frame diamond runs use $P=3,D_c=1,m=3/4,\epsilon=1/16,w=1/2$, beacon threshold one and independent reception probability $1/2$. The tree uses margins 0 and 15, the legacy update with full gain, the retained update at windows one and two with full gain, and the five-attempt retained setting with gain $1/10$. These finite checks supplement the proofs. They do not estimate performance on deployed radios.

**Lean boundary.** [TreeLag](../../lean/Sea/TreeLag.lean) checks the two-probe algebra, formula (1), strict separation and the conditional high-contrast inequalities for rational parameters. The conditioning argument, expectations and two-hop extension are written proofs.

## Connected nodes

- Uses [Five checks on a collection tree](../../anchors/tree.md)
- Uses [What CTP, BCP and quickest detection already establish](../oracles/tree-literature.md)
- Uses [Delayed departure counts cap the effective age of every report](age-receipt.md)
- Uses [An age–capacity theorem for scheduled networks with finite storage](age-payoff.md)
- Enables [Sufficiently old reports always bound tree deliveries from below](../friction/tree-lag.md)
- Enables [The value of delayed path receipts on independent link clocks](tree-ack.md)
- Enables [Delivery and radio price switch at different coherence times](tree-cross.md)
- Enables [Independent checks on local feedback and the crossover](../oracles/tree-oracle.md)
- [Research index](../../INDEX.md)
