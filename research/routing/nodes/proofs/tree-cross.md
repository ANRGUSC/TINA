---
id: "proof-tree-cross"
title: "Delivery and radio price switch at different coherence times"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-tree-lag", "anchor-tree", "oracle-tree-literature", "oracle-tree-sweep"]
enables: ["friction-tree-cross", "oracle-tree-oracle", "proof-tree-silence", "causeway-tree"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/TreeCross.lean", "theorems": ["Sea.TreeCross.blend_strict", "Sea.TreeCross.blend_rows", "Sea.TreeCross.adjacent", "Sea.TreeCross.row_strict", "Sea.TreeCross.value_strict", "Sea.TreeCross.row_scale", "Sea.TreeCross.value_scale", "Sea.TreeCross.rational_strict", "Sea.TreeCross.rational_le", "Sea.TreeCross.rational_tie_unique", "Sea.TreeCross.positive_below", "Sea.TreeCross.negative_above", "Sea.TreeCross.delivery_increasing", "Sea.TreeCross.delivery_bracket", "Sea.TreeCross.price_increasing", "Sea.TreeCross.price_bracket", "Sea.TreeCross.delay_increasing", "Sea.TreeCross.delay_start", "Sea.TreeCross.scales_positive", "Sea.TreeCross.rational_signs"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/tree_cross.py", "command": "python scripts/experiments/tree_cross.py", "last_exit_code": 0}]}
extension_hooks: ["H89"]
---

# Delivery and radio price switch at different coherence times

**Target 3, rungs 5–6.** There are two sharp thresholds in the seven-frame example below. As the probability of redraw rises, the local queue sender first becomes cheaper, then delivers more. Its delivered packets have **higher mean delay everywhere**. These are expectations for a specified burst. Neither the roots nor their number can be read off from the timer and estimator alone.

## A fixed-rate method for any finite horizon

Start with the [local radio](../sea/tree-model.md). Fix the traffic law, finite network, scheduler, both causal policies and initial conditions independently of $r$. Let $m$ be the number of potential redraw flags over the horizon. Each is independently set with probability $r$. Use one flag per boundary for a common clock, one per link and boundary for independent clocks. A flag can trigger an arbitrary fresh joint state, including a return to the same state. Pre-sample flags for unused links too. If $F$ is any integrable trace total, including the count in a delay bin, then
$$
 E_r F=\sum_{j=0}^m {m\choose j} r^j (1-r)^{m-j} f_j ,
$$
where $f_j$ averages over a uniform set of $j$ flags and all remaining randomness. This is conditioning on the flags, **not** conditioning on which links changed value. The hypothesis is that given the flags the remaining law does not depend on $r$. Distinct redraw rates give a polynomial in several variables by grouping the flags. Adaptive actions, endogenous observations, finite caps, retransmissions and timer resets require no further independence.

Use $Y,C,L$ for expected deliveries, total transmissions including control, and the sum of delivered delays, with subscripts $t,q$ for the tree controller and queue sender. For positive delivery means the three polynomials
$$
 Y_t-Y_q,\qquad Y_t C_q-Y_q C_t,\qquad Y_t L_q-Y_q L_t
$$
are positive precisely for a tree advantage in rate, pooled price and pooled delay, respectively. They have degrees at most $m,2m,2m$. Thus, except for metrics tied identically, there are at most $5m$ interior boundaries counting all three metrics together. A single threshold on both rate and price would require more structure. Screening a family of window lengths or timer settings requires computing the signs for each. For example, a change in the accounting weight on a control packet, keeping the schedule fixed, enters the price comparison affinely. Dividing separate run averages by their own random denominators would define a different question.

## A diamond with three regimes

![Delivery and price under the same redraw probability](../../tree.svg)

The [enumerator](../../scripts/experiments/tree_cross.py) checks the plot against the same polynomials. Run it with `--write` to rebuild the figure.

Use initial cost 10 on every edge and incumbent A. Offer two packets in frame 0 and one in each of frames 1 through 6. Both policies start empty with $K=4$, cap $R=3$ per hop, $W=3$, gain $g=5$, fixed failure sample 50 and beacon window $B=3$. The tree uses strict margin 15. The local queue sender uses $V=1$. A and B both broadcast in frame 3 (period four, no jitter or resets). Each pays the whole turn and independently reaches the source one frame later with probability $24/25$. The tree gets costs, the queue sender gets backlogs. Only the sending node receives each data acknowledgement, immediately. Both entrances succeed with probability $49/50$. No occupancy oracle or remote controller is used.

The two exits start with independent fair signs. Their low and high ACK probabilities are $(1/20,19/20)$ and $(4/5,19/20)$. Redraw independently at the same fixed $r$ on every frame boundary. The following statements also hold with one common flag and independent fresh signs. Let $r_C$ mark price equality and $r_Y$ rate equality. Then

$$
 0.32370065<r_C<0.32370066,\qquad
 0.58962115<r_Y<0.58962116 .
$$

| Range | More delivered | Fewer transmissions per delivery | Less delay among deliveries |
|---|---|---|---|
| $0\le r<r_C$ | Tree | Tree | Tree |
| $r_C<r<r_Y$ | Tree | Queue | Tree |
| $r_Y<r\le1$ | Queue | Queue | Tree |

At either root only its named metric ties. In units of mean redraw interval $1/r$, the tree wins both beyond about 3.089 frames and the queue wins both below about 1.696 frames. The windows count actual attempts and are not deterministic delays. In particular, a single control turn can change which relay gets the rest of this burst.

| $r$ | Sender | Rate | Price | Mean delay | Tail drops | Cap drops | Final stock |
|---:|---|---:|---:|---:|---:|---:|---:|
| 1/5 | Tree | .5464 | 4.166 | 2.746 | .140 | .719 | 3.317 |
| 1/5 | Queue | .4777 | 4.293 | 3.307 | .032 | .437 | 4.187 |
| 1/2 | Tree | .5122 | 4.367 | 3.011 | .208 | .547 | 3.659 |
| 1/2 | Queue | .4981 | 4.195 | 3.440 | .031 | .362 | 4.120 |
| 4/5 | Tree | .4844 | 4.551 | 3.186 | .277 | .404 | 3.929 |
| 4/5 | Queue | .5135 | 4.116 | 3.532 | .031 | .284 | 4.090 |

Drops and stock are **counts per burst**. At $1/5$ the queue drops fewer packets yet also delivers fewer because it ends with more residents. A delivery advantage over a short interval does not itself establish a tail-drop advantage.

## Proof by exact evaluation

[tree_cross.py](../../scripts/experiments/tree_cross.py) runs the [same scheduler](../../scripts/experiments/tree_sim.py) on the binary tree of observable outcomes. Complete each prefix by zeros and record that leaf. For every subsequent attempted transmission on that completion, branch on its being the *first* future one. Decisions up to the chosen transmission are unchanged by causality. Thus these continuations are disjoint and exhaustive by induction. The script visits 17,700 tree leaves and 4,563 queue leaves, including drops and missed control frames. Unused potential outcomes integrate to one.

For independent exits, write $x=1-r$. Maintain each exit's total likelihood $a$ and high-minus-low mass $d$, starting at $(1,0)$. Across $k$ frames multiply $d$ by $x^k$. For observation likelihoods $m\pm u$ in the high and low states use
$$
 (a,d)\gets (ma+ud,ua+md).
$$
Multiply the final total masses and the probabilities of observed control and entrance trials. These likelihoods apply to a **fixed leaf**, whose actions are prescribed by its own past. For the common clock propagate four masses instead, replacing the vector across a gap by $x^k$ times itself plus $(1-x^k)$ times its mass spread uniformly. The script checks total probability one, stock conservation as polynomial identities and both clocks' complete coefficient vectors. Their equality here is specific to this example. Only A can supply exit evidence before the broadcast. There are no earlier reports, the first three source attempts cannot trigger an estimate update before the third, and B has no data turn in frame 3. After the broadcast, source decisions use no further exit information. Conditional on the prefix and the entrance and reverse coins, the source commands for the rest of the burst are fixed. B still has its stationary sign at the broadcast even given the previous redraw flags. Each exit's future marginal evolution is the same on either clock. All six expected totals add over the nodes. This argument does not give the same distribution of their sum.

For a polynomial $\sum_{j=0}^n a_j x^j$, the degree-$n$ Bernstein coefficients are $b_i=\sum_{j\le i} a_j {i\choose j}/{n\choose j}$ by expanding $(x+(1-x))^{n-j}$. Its derivative has coefficients $n(b_{i+1}-b_i)$ at degree $n-1$. The rational checks give strictly increasing coefficients on all three comparisons, of degrees 6, 10 and 11 in order. The delay comparison starts positive. The other two start negative and end positive. Opposite signs at the displayed rational endpoints and strict monotonicity certify the unique roots. JSON includes all powers and coefficients for independent inspection. The polynomial argument is written mathematics. The leaf and sign computations are Python, without Monte Carlo or root fitting.

The burst was selected to expose both reversals. The same expectations per block hold if every seven frames a deadline discards residual inventory and resets the protocol state, while the hidden channels continue in stationarity. This follows by linearity without any independence between blocks. There is no such reset in the [longer paired runs](../oracles/tree-sweep.md). The [testbed comparisons](../oracles/tree-literature.md) motivate testing airtime, interference and alternate paths. They did not impose this burst, these probabilities or this reset. These roots have no interpretation as deployed CTP or BCP constants.

**Lean boundary.** [TreeCross](../../lean/Sea/TreeCross.lean) checks monotonicity by iterated linear interpolation and the indicated signs outside the open brackets at every rational redraw rate, given the three lists of integer coefficients. The script compares every input and scale with its own computation. The real-root argument is written. For evidence that contrast matters, see [the same clocks at a smaller amplitude](../friction/tree-cross.md).

## Connected nodes

- Uses [What one noisy acknowledgement buys between two report ages](tree-lag.md)
- Uses [Five checks on a collection tree](../../anchors/tree.md)
- Uses [What CTP, BCP and quickest detection already establish](../oracles/tree-literature.md)
- Uses [When the queue stops sampling its own route](../oracles/tree-sweep.md)
- Enables [Equal means and coherence fix both winners](../friction/tree-cross.md)
- Enables [Independent checks on local feedback and the crossover](../oracles/tree-oracle.md)
- Enables [When the queue sender stops learning, and how to keep it transmitting](tree-silence.md)
- Enables [What does a failed attempt teach the next sender?](../../causeways/tree.md)
- [Research index](../../INDEX.md)
