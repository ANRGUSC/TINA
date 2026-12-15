---
id: "proof-tree-depth"
title: "How long a route change takes to reach a fork"
state: "S7"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["sea-tree-model", "oracle-tree-literature", "anchor-tree"]
enables: ["oracle-tree-oracle"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/tree_depth.py", "command": "python scripts/experiments/tree_depth.py", "last_exit_code": 0}]}
extension_hooks: []
---

# How long a route change takes to reach a fork

**Target 3, rung 4.** Three hops from a cost increase, a reset cuts the mean time to switch from **79.48 to 43.56 frames** in the example below. Only 5.55% of the reset updates beat an independent redraw clock of rate $1/8$. A smaller increase reaches the fork just as quickly but never changes the route. Allowing the first two nodes to select each other leads to a different delay. Five successful reports in alternating directions can be needed to break the loop.

## A single advertised change

Use the [local radio](../sea/tree-model.md). Data flow from $v_k$ through $v_{k-1},\ldots,v_0$ to the sink. Only $v_k$ also has a direct alternative. At the start of frame 0 the cost at $v_0$ increases by $\Delta>0$ and stays there. Start with consistent old reports. Hold link estimates fixed thereafter (gain zero). This isolates propagation **after** detection. Every sender gets immediate acknowledgements only for its own data attempts. There are no broadcast acknowledgements, service receipts or remote queue reads. Any positive finite per-hop retry cap is allowed. Each transmitted beacon, even a lost or redundant one, occupies the entire turn at its sender. The fork has no broadcast duty and always has a packet.

Let $T$ be the first frame in which the change reaches $v_k$. Messages from $v_{i-1}$ arrive at $v_i$ after $d\ge1$ frames, before its turn. Old messages cannot overtake new ones. Every intermediate node adds a fixed link estimate, so the increase is exactly $\Delta$ at every hop. For old total $C$ on the line and alternative cost $A\ge C$, the switch time is
$$
 \begin{cases}
 T & C+\Delta-A>\theta,\\
 \infty & C+\Delta-A\le\theta .
 \end{cases}
$$
With gaps in traffic the first case waits for the first decision opportunity at or after $T$. The margin governs the decision. A positive threshold $J$ triggers a timer reset when $\Delta\ge J$. Below threshold the ordinary timer still sends. Setting $J=0$ disables resets.

## Distribution at fixed link redraw rates

On each control edge independently, start a two-state chain at its stationary row $\pi$ with transition
$M=(1-r)\mathrm{Id}+r\mathbf1\pi$ per frame. Use the edge's own fixed $r$. Reception in state $x$ has probability $p_x$ with fresh trial coins. Put $q_x=p_x$ in the base model. An optional independent probability $s$ of suppressing a scheduled transmission gives $q_x=(1-s)p_x$ and uses no airtime when suppressed. This independent thinning is a test variant. The timer still advances. Set $Q=\operatorname{diag}(q)$.

Each interval of length $I$ has one scheduled offset $u$, uniform on $\lfloor I/2\rfloor,\ldots,I-1$ with independent draws, or $I-1$ without jitter. Compare two calendars.

* **Fixed.** Intervals of length $H$ start together at frame 0. An incoming update leaves the calendar intact.
* **Reset.** On first learning the increase, including at the origin, cancel the pending emission and start a fresh interval of length $L$ that frame. On expiry go to $\min(2I,H)$. Later copies of the same value cause no reset.

**Exact recursion.** With $j$ hops left let $h_{j,I,a}(z)$ be the column of generating functions of the remaining delay, conditional on the current edge's channel state, interval length $I$ and phase $a$ (frames since interval start). Let $g_{j,a}=\pi h_{j,H,a}$ for fixed timers and $g_{j,0}=\pi h_{j,L,0}$ for resets. Use $g_{0,a}=1$ for every phase. Then $G(z)=g_{k,0}(z)=\mathbb E z^T$, so $[z^t]G=\Pr(T=t)$ and $G'(1)=\mathbb E T$.

Write $b=I-a$, $w=(u-a)^+$, $S_u=Q$ if $u\ge a$ and zero otherwise. Set $c=(u+d)\bmod H$ for fixed timers and $c=0$ for resets. With $I'=\min(2I,H)$,
$$
\begin{aligned}
 F &= \mathbb E_u\left[M^w(\mathrm{Id}-S_u)M^{b-w}\right],\\
 h_{j,I,a}(z)
 &= \mathbb E_u\left[z^{w+d} M^w S_u\mathbf1\,g_{j-1,c}(z)\right]
       +z^b F h_{j,I',0}(z).
\end{aligned} \tag{1}
$$
A successful transmission starts the next hop on an independent stationary edge. Its calendar has phase $c$, which need not be uniform. An offset already past or an unsuccessful transmission carries the current channel to the next boundary. These two cases prove (1). Upstream arrivals are independent of the next timer's offsets, including a possibly elapsed one. The first successful send determines first receipt because all transport delays equal $d$.

At $I=H,a=0$ solve a two-by-two system with matrix $\mathrm{Id}-z^H F$. Then work backwards through the shorter intervals or compute the remaining phases at $H$. For the mean, differentiate (1) at one, using $h(1)=\mathbf1$. In particular, a scalar power of a one-hop transform works for identical reset hops. Synchronous fixed timers with jitter generally need the phases in (1).

**Tail bound and solvability.** Let $\epsilon>0$ be the minimum over edges of
$(1-r)\min_x q_x+r\pi q$, treating $q$ as a column. The first scheduled opportunity after the update samples a stationary channel. Between consecutive opportunities there is at least one channel transition. Whatever earlier failures imply about the previous state, the conditional reception chance at the next opportunity is at least $\epsilon$. This argument also covers on/off reception if $r\pi q>0$. Starting even in a specified state, at most the first trial lacks this guarantee, so powers of the cap failure matrix decay geometrically. This justifies the solve for $0\le z\le1$.

Put $\beta=H-1-\lfloor H/2\rfloor$ for fixed timers with jitter and zero otherwise. For $B=k(d+H-1+\beta)$ and every integer $n\ge0$,
$$
 \Pr(T>B+nH)\le
 \sum_{i=0}^{k-1}\binom{k+n}{i}\epsilon^i(1-\epsilon)^{k+n-i},
 \qquad
 kd\le\mathbb E T\le B+Hk(1-\epsilon)/\epsilon . \tag{2}
$$
At entry a missed fixed offset can leave at most $\beta$ frames to the next interval. Every completed interval costs at most $H$, and the successful offset costs at most $H-1$. Couple each eligible trial to an independent Bernoulli success of probability $\epsilon$ using the same uniform and its conditional success probability. Total failures before the $k$ successes are dominated by failures before the $k$th coupled success. This gives both bounds. If every $q_x<1$ on one necessary edge, there is no deterministic deadline.

The fixed, unjittered, $d=1$ case with constant reception $p$ and no suppression gives
$G(z)=[pz^H/(1-(1-p)z^H)]^k$.
All $k$ senders transmit on each common date, so the total beacons before the decision are $kT/H$, including repeats. For jittered resets at $L=4,H=16,d=1$, constant $p$ and $f=1-p$, the mean per hop is
$7/2+7f+14f^2+16f^3/p$.
The mean first offset is $5/2$. The additional mean gaps after successive failures are $7,14,16,16,\ldots$.

## Which changes reach the fork in time?

Take $k=3$, $d=1$, $H=16$, $L=4$, $J=20$, $\theta=15$. Use costs in tenths, with old origin cost 10, three links of cost 10 each, and $A=55$. A rise by 31 switches the fork. A rise by 30 reaches exact equality and leaves it on the line. Both qualify for a reset when enabled. Each reverse edge has $r=1/2$, fair redraws, $p=(1/4,3/4)$ and no suppression.

If the changed origin has an independent probability $\rho$ of a fresh redraw per boundary, the probability of switching **before the next redraw** is $G(1-\rho)$ for the rise by 31. Indeed, couple to the isolated change until the redraw. A switch in frame $t$ requires $t$ boundaries without a redraw, counting a redraw into the same state as a redraw. For several independent expiry clocks independent of propagation, replace $1-\rho$ by the product of their survival probabilities. These are freshness tests for a single change. Overlapping estimator updates or a shared channel and expiry clock require a joint law.

| Calendar | Mean frames | Probability before redraw at $\rho=1/8$ |
|---|---:|---:|
| Fixed, final offset | 96.0002 | 0.000247 |
| Reset, final offset | 48.0235 | 0.041623 |
| Fixed, jitter | 79.4759 | 0.004474 |
| Reset, jitter | 43.5645 | 0.055455 |

A reset can also postpone a send. In the [timer kernel](../../scripts/experiments/tree_kernel.py) with lengths 2 and 4 and no jitter, frames 1 and 5 are due. Resetting at frame 5 moves that send to 6. Resetting every frame forever with $L\ge2$ prevents all sends. Unrestricted suppression can do the same. The isolated-change assumption and the reception floor in (2) matter.

## What a transient loop costs

Take the one-hop case and allow both directions between $A=v_0$ and $B=v_1$. Initially $A$ reaches sink $D$ directly at cost 10, and $B$ via $A$ at 20. Both inter-node costs are 10. The alternative from $B$ to $D$ costs 45. At frame 0 the direct cost at $A$ jumps to $10(n+4)$ for an experiment of $n\ge1$ blocks. Use strict margin 15 and frozen estimates. There is no check excluding a neighbour that points back. Both nodes broadcast their current route cost in the final frame of each block with delay one, independent reception probability $q>0$ in each direction, and no reset. The choice is recomputed on a nonempty data turn. Even while empty a node advertises the current sum through its incumbent.

Offer one packet at $A$ at the start of every block. With retry cap $R$ per hop use a block length $P\ge2R$. The turns run $A$ then $B$, so the last possible data attempt is in frame $2R-2$ of the block. A separate hop limit of **two successful transmissions** discards a packet returning to $A$. Failures consume retry budget only. Unit buffers suffice. There are no tail drops and stock is zero at every block end. The comparison pins $B$ direct from frame 0 with the same old reports, traffic, local acknowledgement rule, control airtime and retry cap.

**Count-up.** $A$ immediately selects $B$ at 30 and stays there. Until $B$ switches, the maximum of the two advertised costs starts at 30 and grows by at most 10 per exchange. Hence the cost via $B$ in block $j<n$ is at most $30+10j$, below the new direct cost at $A$. Starting from the old caches, the useful reports are
$$
 A\to B\ (30),\quad B\to A\ (40),\quad A\to B\ (50),\quad B\to A\ (60),\quad A\to B\ (70).
$$
The first reception lets $B$ compute 40 via $A$. The third makes that 60, exactly 15 above 45. The fifth makes it 80 and qualifies the direct route. At each stage the opposite report can only repeat what is already cached. Simultaneous broadcasts carry pre-reception values, so at most one stage advances per block. If $B$ has no packet when qualified, the loop costs stay high or increase until its next data turn. After switching, $A$ can settle at 55 via $B$, which leaves $B$ direct.

Let $X$ count exchanges through qualification, extending the five required reception trials beyond the horizon if needed. Exactly one direction is useful at each stage. Thus $X$ is the waiting time for five successes in independent Bernoulli trials with probability $q$. Number the blocks from zero. Block $j$ would route an arriving packet back precisely for $j<X$. The expected number of these blocks is
$$
 \ell=\mathbb E\min(n,X)
 =\sum_{j=0}^{n-1}\sum_{i=0}^{\min(j,4)}
   \binom ji q^i(1-q)^{j-i}.
$$

**Deliveries and attempts.** Each data edge has its own stationary Markov law independent of the broadcasts and other edges. For a single edge write $F=(\mathrm{Id}-Q)M$ using its data success probabilities. Its chance of service by attempt $R$ and expected attempts per offered packet are
$$
 x=1-\pi F^R\mathbf1,\qquad
 m=\sum_{i=0}^{R-1}\pi F^i\mathbf1 .
$$
These follow by conditioning on successive failures. Subscripts $a,b,c$ denote $AB,BA,BD$. The start of second-hop service depends only on $AB$ and its direction on the control trials. Hence each second hop starts with its stationary law, even though outcomes in successive blocks can be dependent. By linearity,
$$
\begin{aligned}
 \mathbb E[\text{deliveries}]&=(n-\ell)x_a x_c,\\
 \mathbb E[\text{deliveries missed versus pinned}]&=\ell x_a x_c,\\
 \mathbb E[\text{hop-limit drops}]&=\ell x_a x_b,\\
 \mathbb E[\text{all attempts}]&=2n+nm_a+x_a(\ell m_b+(n-\ell)m_c).
\end{aligned}
$$
Cap drops are the remaining offers. Set $\ell=0$ for the pinned case. Counting expired hop limits alone misses the effect of different success probabilities on the return and direct legs.

For $n=8,R=2,P=4,q=3/4$, take fair data redraws at $r=1/2$, probabilities $(1/4,3/4)$ on $AB,BD$ and $(1/8,5/8)$ on $BA$. Then $\ell=106043/16384$, $(x_a,x_b,x_c)=(23/32,37/64,23/32)$ and the expected loss is **$56096747/16777216$ deliveries**. The table pools expected totals over 32 frames. Each row includes 16 beacons. Mean delay among deliveries is $37/23$ frames in both rows, since on either delivered leg the second attempt is needed with conditional probability $7/23$ and the two turns can share a frame.

| Rule | Deliveries | Cap drops | Hop-limit drops | All attempts | Attempts per delivery |
|---|---:|---:|---:|---:|---:|
| Count-up | 0.7892 | 4.5214 | 2.6894 | 37.2065 | 47.1454 |
| Pinned direct at $B$ | 4.1328 | 3.8672 | 0 | 36.6250 | 8.8620 |

## Scope and checks

The [source comparison](../oracles/tree-literature.md) separates the Trickle dissemination experiments from CTP's local recovery after twelve failed sends. It also documents CTP's inconsistency resets and the difference between published suppression and the pinned timer. [Hedrick, RFC 1058, §§2.2–2.2.2](https://www.rfc-editor.org/rfc/rfc1058#section-2.2) explains count-up, split horizon and triggered updates. The two-node calculation omits those repairs to isolate the cost of allowing a return. Neither this hop limit nor a symmetric cost-change trigger is a claim about a deployed implementation. No comparison uses free queue information.

Run [tree_depth.py](../../scripts/experiments/tree_depth.py) with Python 3. It solves (1) with rational arithmetic, checks the constant-probability formulas and enumerates the [kernel's](../../scripts/experiments/tree_kernel.py) jitter choices for 24 two-hop laws through frame 16. Forward filtering checks the transform and mean against bounds for the unenumerated tail and checks (2) at the available cutoffs. A separate frame enumeration tracks all three data states, actual cached reports, the incumbent and retries over eight blocks for both rules. The general laws are written proofs. The finite checks cover the stated specializations.

## Connected nodes

- Uses [The local radio and the two forwarding rules](../sea/tree-model.md)
- Uses [What CTP, BCP and quickest detection already establish](../oracles/tree-literature.md)
- Uses [Five checks on a collection tree](../../anchors/tree.md)
- Enables [Independent checks on local feedback and the crossover](../oracles/tree-oracle.md)
- [Research index](../../INDEX.md)
