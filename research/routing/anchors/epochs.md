---
id: "anchor-epochs"
title: "What survives a third relay epoch?"
state: "S0"
track: "anchor"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-persistence"]
enables: ["sea-epoch", "sea-renewal", "oracle-epochs", "refuted-fixed-priority", "refuted-short-memory", "proof-epoch-entry", "anchor-rare"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "anchors/scripts/epoch_anchors.py", "command": "python anchors/scripts/epoch_anchors.py", "last_exit_code": 0}]}
extension_hooks: []
---

# What survives a third relay epoch?

The least-occupied rule $g$ minimizes loss in the [two-epoch experiment](../nodes/proofs/persistence.md). **One change on offer four beats it in three epochs**, even with the original graph and independent redraws. The gain comes one epoch after the change.

These checks use the [original packet rules](../nodes/direct/relay-hold.md). A, B and C have bits $1,2,4$. Exit mask $m$ marks working exits, queue mask $q$ marks occupied buffers. The redraw weights in mask order $0,\ldots,7$ are $(1,5,5,5,5,5,5,1)/32$. Start on A with empty buffers. Each change loses one offer. Admission precedes service, and every resident attempts its exit even during setup. Recovery runs once after all $3E$ offers. Rule $g$ takes a least-occupied relay, stays on ties and otherwise uses A, B, C order.

## 1. Six offers as a control

At $p=0$ and $E=2$, the only traffic bit available for the second held command is $A_0$. Fixing all earlier monitoring masks leaves the traffic law unchanged. The resulting 27 maps choose the first route and one second route for each value of $A_0$. Mixing maps cannot improve either minimum since deliveries are positive and the pooled ratio is a delivery-weighted average.

| Policy | Mean drops | Mean attempts / mean deliveries |
|---|---:|---:|
| Held, minimize drops then attempts | $9/4$ | $17/5$ |
| Held, minimize pooled cost | $3$ | $13/4$ |
| Per-slot $g$ | $19/16$ | $887/308$ |

To check the queue loss bound by hand, the last three slots cost at least $1/2$ in expectation if the installed queue is empty and $3/2$ if full. In the empty case an initial change loses one, and staying loses at least one if the exit fails. In the full case the first offer is lost anyway. The route installed on that offer is dead with probability $1/2$, forcing another loss within the next two slots.

Changing on offer one therefore costs at least $3/2$ overall. Staying on A gives a first success or failure with equal probability. On success the remaining loss is at least $1/2$. On failure offer two is lost. To save offer three one must change on offer two and stay on the new route, which fails with conditional probability $6/16$. Losing offer three instead would cost at least $2+1/2$ on this branch. Thus the lower bound is
$$
\tfrac12\cdot\tfrac12+\tfrac12(1+\tfrac12+6/16)=19/16,
$$
attained by $g$.

## 2. A packet survives two changes

Take three all-dead masks $(0,0,0)$ and hold A, then B. Packet 1 occupies A and packet 5 occupies B. The first two epochs accumulate $(S,R,F)=(1,3,8)$ for setup losses, rejections and failed exit attempts. At the last review $q=3$. For deliveries $Y$ including recovery, $Y=9-S-R$ and attempts $T=2Y+R+F$.

| Held sequence | $S$ | $R$ | $F$ | $Y$ | $T$ |
|---|---:|---:|---:|---:|---:|
| ABA | 2 | 5 | 14 | 2 | 23 |
| ABB | 1 | 6 | 14 | 2 | 24 |
| ABC | 2 | 4 | 16 | 3 | 26 |
| ABA with erroneous recovery each epoch | 2 | 4 | 7 | 3 | 17 |

On ABA the last setup leaves A full. Offers eight and nine both bounce. On ABC offer eight fits, so C is the unique best continuation for loss. Early recovery makes all three continuations tie on deliveries.

## 3. An unreported old bit changes the price of returning

Set $p=0$. After holding C then B, the final review has received $A_0,B_0,A_1$ from the traffic epochs. Fix those three bits to one and all pre-traffic masks to zero. The histories $(3,1,0)$ and $(7,1,0)$ give identical reports. Their queues at the review are $6$ and $2$. Choosing C gives ledgers $(S,R,F,Y,T)$ of $(3,4,13,2,21)$ and $(3,2,7,4,17)$. The report for $C_0$ arrives too late to distinguish them.

Pooling **all** compatible traffic histories, B is full with probability $5/8$. C is full exactly when it failed in both old epochs, with probability $(5/6)(5/8)=25/48$. A is empty. A full relay that becomes live rejects the first offer on a stay, but clears during a change. The three conditional expected losses in the final epoch are
$$
D_A=3/2,\qquad D_B=1+5/8=13/8,\qquad
D_C=3/2+\tfrac12(25/48)=169/96.
$$
Forgetting just the older resident falsely ties C with A. Clearing both makes B look best at one drop. This is a conditional comparison after a specified pair of commands.

## 4. A profitable one-slot deviation

At $E=3$ let $h$ follow $g$ except when the first four pre-offer queue masks are $(0,1,1,3)$. Then stay on B for offer four and resume $g$. This event has probability $6/32$ for every $p$. A failed on offer one, the sender changed to B, and B failed on offer three. Both policies lose offer four. Staying lets the sender see whether B has cleared before deciding on offer five.

For each middle exit mask, the entries give the three middle actions, middle drops and queue mask before offer seven. The commands here run **per slot**.

| Mask | Weight | $g$ | $h$ |
|---:|---:|---|---|
| 0 | 1 | CCC, 2, 7 | BCC, 2, 7 |
| 1 | 5 | CCA, 2, 6 | BAA, 2, 2 |
| 2 | 5 | CCB, 2, 5 | BBB, 1, 1 |
| 3 | 5 | CCA, 2, 4 | BBB, 1, 0 |
| 4 | 5 | CCC, 1, 3 | BCC, 2, 3 |
| 5 | 5 | CCC, 1, 2 | BAA, 2, 2 |
| 6 | 5 | CCC, 1, 1 | BBB, 1, 1 |
| 7 | 1 | CCC, 1, 0 | BBB, 1, 0 |

At $p=0$ the middle drops tie in expectation. With zero or one resident in this table, the installed route is empty and the last epoch costs $16/32$ under $g$. With two residents it costs $17/32$. The extra loss occurs on the all-dead draw, when the first offer fills the last free buffer. With three residents the cost is $49/32$ since offer seven is lost too. Thus masks 1 and 2 each save $1/32$ in expected future drops. Conditional remaining losses are $131/64$ and $1043/512$. The unconditional gain is
$$
(6/32)(10/32)(1/32)=15/8192.
$$
This lowers mean drops from $14759/8192$ to $1843/1024$.

On this prefix a copy at the second boundary leaves both policies on a live route or both completely full. A copy at the first boundary restricts the event to middle masks 0 and 4, costing $h$ one extra drop on 4 and leaving identical final states. Conditioning on the two copy coins gives
$$
\mathbb E[D_g-D_h]=\frac{15}{8192}(1-p)^2-\frac5{32}p.
$$
Consequently $g$ is strictly suboptimal whenever $3(1-p)^2>256p$. The calculation establishes a feasible improvement. It gives no lower bound on the optimum and says nothing by itself about the number of crossings.

## 5. Frozen masks on any number of parallel relays

Let $p=1$, with $m$ unit relays, $L\ge2$, $N=LE\ge2m-1$, initially installed A, and enough monitoring history to report every frozen exit before traffic. Let $X$ be the random set of live relays with any law and $d=\Pr(X=\varnothing)$. For a permutation $\pi$ starting with A, let $P_j(\pi)$ be its first $j$ relays. The two minimum mean losses are
$$
\begin{aligned}
R^*&=\Pr(A\notin X,\ X\ne\varnothing)+d\bigl(N-\min(E,m)\bigr),\\
Q^*&=d(N-m)+\min_{\pi}\sum_{j=1}^{m-1}
\Pr(X\ne\varnothing,\ X\cap P_j(\pi)=\varnothing).
\end{aligned}
$$

The held controller knows $X$. It stays on live A or changes once to a live relay. With A dead at least one loss is unavoidable. If all are dead it can fill one new buffer each epoch until exhausted.

For a queue policy fix its private coin and run it on the hypothetical all-dead history. Order relays by first installation, counting A first even if the policy immediately switches. Append any omitted relays. If the first live relay in that order has index $k$ starting at one, observations coincide with the all-dead history up to its installation. Reaching it costs at least $k-1$ changes. If never reached, at most $k-1$ offers fit, so $N-(k-1)\ge k-1$ losses follow. An all-dead run loses at least $N-m$. Summing these bounds gives the displayed minimum over orders. A fixed minimizing order attains it by trying each relay once, changing after failure and staying after success. Even the last relay can be tried by slot $2m-1$.

For the original exchangeable law every order starting on A ties. For $E\ge2$ the formulas reduce to
$$
R^*=(15+3E-\min(E,3))/32,\qquad Q^*=(3E+17)/32.
$$
The two-epoch values are $19/32$ and $23/32$. Three epochs give $21/32$ and $26/32$. At two epochs, breaking held loss ties by attempts gives pooled cost $355/173$. The [policy fixed across persistence values](../nodes/proofs/persistence.md) achieves the same frozen loss at cost $357/173$.

## Replay

Run [epoch_anchors.py](scripts/epoch_anchors.py) with Python 3. It emits exact JSON, checks packet conservation and uses no optimizer imports. The three-epoch comparison replays both policies on all 512 mask triples, allowing a redraw to repeat its predecessor. At the frozen boundary it enumerates held schedules separately for each visible mask at $E=2,3,4$. The general frozen formulas and the six-offer queue lower bound are proved above.

## Connected nodes

- Uses [Three sharp crossings on the same three-relay graph](../nodes/proofs/persistence.md)
- Enables [What one held relay command costs](../nodes/sea/epoch.md)
- Enables [One copy inequality and one redraw inequality control every horizon](../nodes/sea/renewal.md)
- Enables [Nine-offer checks of report memory and queue rules](../nodes/oracles/epoch-oracle.md)
- Enables [The fixed A, B, C order among vacant relays remains optimal](../nodes/oracles/fixed-priority.md)
- Enables [Latest reports plus previous commands always suffice](../nodes/oracles/short-memory.md)
- Enables [From relay actions to a strict comparison of optimized losses](../nodes/proofs/epoch-entry.md)
- Enables [What one rare redraw can cost](rare.md)
- [Research index](../INDEX.md)
