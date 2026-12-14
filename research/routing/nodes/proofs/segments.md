---
id: "proof-segments"
title: "One crossing at every horizon of at least two epochs"
state: "S7"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-queue-epochs", "proof-frozen", "sea-renewal-flags", "sea-odds"]
enables: ["proof-horizon", "proof-tail-epochs", "proof-visibility", "proof-efficiency", "anchor-rare", "proof-rare-general", "oracle-rare", "proof-equal", "proof-rare-held", "proof-rare-law", "proof-growing", "hybrid-bracket", "proof-slow", "proof-held-rate", "oracle-rate", "proof-rate-frozen", "proof-slow-limit", "proof-slow-short", "proof-queue-rate"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/segments.py", "command": "python scripts/experiments/segments.py", "last_exit_code": 0}]}
extension_hooks: []
---

# One crossing at every horizon of at least two epochs

Use three relays with unit queues, three-slot epoch holds, one offer
lost per switch, initially installed A and initially empty queues.
Traffic runs for $E$ epochs without intermediate drain. A switch also
takes a service opportunity from the source, but every nonempty relay
still tries to exit in that slot. The live mask is copied with
probability $p$, otherwise redrawn independently with weight 1 on each
of the empty and full masks and 5 on each of the other six masks,
in units of $1/32$. Write $r=1-p$.

The held controller receives every exit bit at its fixed positive
integer age. Let $a$ be the largest of the three ages, originally 3.
Monitoring starts at epoch $-a$ in stationarity. Bits are dated and
arrive at the boundary in time for that epoch's action. No observation
before installation exposes the current traffic innovation. The held controller sees only dated reports and its own actions, with no queue or sink feedback. The
queue-only controller sees all queues before each slot, its own
actions and the law. A first-hop success reveals no other link state.

Let $R_E$ and $Q_E$ be the minimum expected drops in these two classes,
$D_E=R_E-Q_E$, and $C_E$ the loss of the following fixed queue-only
**recency rule**. Start with order A, B, C. Stay if the installed
queue is empty or all queues are full. Otherwise switch to the first
empty queue in the order. After admission and before exit service,
move every occupied lane to the front, keeping the internal order in
each group. This promotion uses only pre-offer queues and the action.
The separate fixed-priority rule $g$ omits the promotion.

## Results

For any such report ages and every $E\ge2$, **there is exactly one
$p_E\in(4/5,1)$ at which $R_E=Q_E$**. The optimal queue-only class
loses less below it and the optimal held class loses less above it.
For $E=1$, a held policy costs at least $17/32$ and the queue rule
costs $16/32$, so there is no equality. The single-crossing theorem
uses the [independent queue-optimality proof](queue-epochs.md) only
on $[4/5,1]$.

For the original ages $(1,2,3)$ and $E\ge3$, write
$\lambda=p+17r/32$. Then

$$
 -5+r\{14+(8+15\lambda)(E-1)\}
 \ \le\ 32(R_E-C_E)\ \le\ 32D_E\
 \le\ -5+(240E-138)r .
$$

At $E=2$ improve the lower constant from $-5$ to $-4$ and use the
upper bound $-4+338r$. At $p=1$ the exact optimal difference is $-5/32$ for
$E\ge3$ and $-4/32$ for $E=2$. In particular, for $E\ge3$,

$$
 \frac{5}{240E-138}\le 1-p_E\le
 \frac{5}{14+(8+15\lambda_E)(E-1)},\qquad
 \lambda_E=p_E+17(1-p_E)/32 .
$$

For arbitrary fixed finite ages the lower loss bound is unchanged.
The upper slope becomes $a(61E-27)+57(E-1)$ for $E\ge3$ and
$94a+56$ for $E=2$. Consequently $1-p_E=\Theta(1/E)$, with

$$
 \frac{5}{61a+57}\le\liminf E(1-p_E)
 \le \limsup E(1-p_E)\le\frac5{23}.
$$

Both optimal expected losses per epoch have limits. For every fixed
$p<1$, the queue class wins in the long run and

$$
 \frac{r(8+15\lambda)}{32}
 \le \lim_{E\to\infty} \frac{D_E}{E}
 \le \frac{r(61a+57)}{32} .
$$

Divide by three for losses per offer. At $p=1$ the normalized gap is
zero. The same bounds and uniqueness reasoning apply to $R_E-C_E$
and, separately, to $R_E-g_E$ without using queue optimality.
A componentwise increase in report ages can only move the optimal
crossing weakly towards one.

## Epoch accounting

Use a live mask $z$, an occupancy mask $q$ and installed route $i$.
Write $|q|$ for popcount. Bit 0 is A, bit 1 is B and bit 2 is C.
Let $b_i(z)$ indicate a bad exit. Write $d$ for drops in one epoch,
$q'$ for its terminal queues and $j$ for its terminal route.

The held action $j$ incurs
$$
 d=
 \begin{cases}
 q_i+2 b_i(z),& i=j,\\
 1+(1+q_j)b_j(z),& i\ne j.
 \end{cases}
$$
A switch into a full relay that stays bad loses all three offers.
Installation uses a slot and all occupied exits serve in that slot.
The chosen queue ends full exactly when its exit is bad. This last
identity holds for the held controller. For both policies all live
queues end empty. On the all-dead mask, admission alone accounts for
the change in storage, so $d=3+|q|-|q'|$.

All numerical checks in this note are reproducible by running
[segments.py](../../scripts/experiments/segments.py). It independently
checks each bit transition against an explicit packet ledger on all
$24\cdot8\cdot4=768$ incoming state, mask and control combinations.
The fourth control is the slotwise rule $g$. The script also checks
all $24\cdot8\cdot6=1{,}152$ recency transitions,
including each possible incoming order. The proof beyond one epoch
uses invariants, so the computation uses no horizon cutoff.

## A potential for the queue rule

At a boundary after an epoch set $W=b_i(z)$ using the **completed**
epoch's mask and final route. It need not be observable to the rule.
It can equal one when the installed queue is empty. On a copied mask,

$$ d_g + W_{\rm new}-W_{\rm old} \le 3\,{\bf1}_{z=0}. $$

Here the subscript $g$ in the drift calculation can denote either
queue rule. For a nonempty live set and a working installed route,
the queue rule stays and loses nothing. For fixed priority, the only
post-epoch triples $(z,i,q)$ with
a nonempty live set and a failed installed route are

| $z$ | $i$ | $q$ |
|---:|:---:|---:|
| 2 | A | 5 |
| 4 | A | 3 |
| 4 | B | 1 |
| 4 | B | 3 |

Each costs exactly one drop on a copy and ends installed on a live exit.
The all-dead case follows from $W=1$ and at most three drops. The
one-epoch check enumerates all incoming states, including states the
rule may never encounter. One copy from each of the 39 resulting
poststates gives a fixed state for every further copy.

For recency, every poststate with a nonempty live set and a failed
installed exit has exactly two full queues. One of them is installed,
and the sole empty route works. Thus the next copy loses one and
stabilizes. This test covers all 102 resulting poststates including
their order and mask.

For an independent redraw and fixed priority, the following table gives
$32\,\mathbb E[d_g+W_{\rm new}\mid q,i]$ by incoming state. A mask
weighs 5 unless empty or full, in which case it weighs 1.

| Installed $\backslash$ occupied mask | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 22 | 49 | 17 | 49 | 22 | 49 | 18 | 50 |
| B | 22 | 17 | 49 | 49 | 22 | 18 | 49 | 50 |
| C | 22 | 17 | 22 | 18 | 54 | 49 | 49 | 50 |

For recency the corresponding numerator depends only on the number
of full queues and whether the installed one is full.

| Number full | Installed empty | Installed full |
|---:|---:|---:|
| 0 | 22 | impossible |
| 1 | 17 | 49 |
| 2 | 18 | 49 |
| 3 | impossible | 50 |

If the installed queue is full then $W_{\rm old}=1$. Thus a redraw
costs at most $22/32$ in expectation after subtracting $W_{\rm old}$,
including the case with numerator 54. At epoch 0 the expected cost
including $W_{\rm new}$ is exactly $22/32$ by stationarity. If the
first mask is all-dead, $g$ stores two packets and stores the third
on the next copy, giving one unit of slack in the copy inequality.
Finally $W_{\rm end}\ge {\bf1}_{z_{\rm end}=0}$.

## A potential for the held controller

After epoch $t$ use

$$
 h_t=
 \begin{cases}
 |q'|-3,& z=0,\\
 \lambda_t b_j(z),& z\ne0 .
 \end{cases}
$$

Here $0\le\lambda_t\le1$ and the last coefficient is zero. Consequently
$h_{\rm end}\le0$. On an all-dead copy,
$d_R+h_t-h_{t-1}=3$. On a nonempty copy, $d_R+h_t$ is nonnegative
and is at least one if the previously installed queue is full. Every
action then loses the first offer.

On a redraw, condition on the whole past and the selected action
before the fresh mask. The bound

$$
 32\,\mathbb E[d_R+h_t\mid\text{redraw, past, action}]
 \ge 30+15\lambda_t+17q_i
$$

holds for every incoming state. In a nonempty mask the selected exit
is bad with unconditional mass $15/32$ and costs at least two drops,
with the additional potential $\lambda_t$. A stay adds $31q_i$ in
the numerator. A change adds at least 16 from a working target.
On the all-dead mask the adjusted cost is $|q|\ge q_i$.

Choose $\lambda_t=\lambda$ except in the final epoch. For an old
nonempty mask the expected amount available to repay $h_{t-1}$ is at
least $(p+17r/32)q_i=\lambda q_i$. For an old dead mask the
previous potential is nonpositive, and its copy costs exactly three
after adjustment. Therefore every internal boundary contributes at least

$$
 \mathbb E[(d_R+h_t-h_{t-1})-(d_g+W_t-W_{t-1})]
 \ge \frac{r(8+15\lambda_t)}{32}.
$$

At the first internal boundary add $p/32$ from the all-dead slack above.
Each epoch can fill at most one new held relay. At the end there are
at most $m=\min(E,3)$ occupied. On the all-dead mask this gives
$W_{\rm end}-h_{\rm end}\ge4-m$, while on nonempty masks the
correction is nonnegative. Its expectation is at least $(4-m)/32$.

At epoch 0, on a copy from monitoring, grant the held controller the
current mask. It still loses at least one on a nonempty mask with A
bad, yielding $15/32$ after including the potential. On a redraw from
monitoring the independent-action bound gives $(30+15\lambda)/32$.
Together the adjusted initial difference has numerator at least
$15p+(30+15\lambda)r-22$. Add the internal contributions and the two
slack terms to obtain

$$
 32(R_E-g_E)\ge
 15p+(30+15\lambda)r-22 +r[8(E-1)+15\lambda(E-2)] +p+4-m
 =-(2+m)+r[14+(8+15\lambda)(E-1)].
$$

The argument also works with every $\lambda_t=0$. This simpler
version gives $-(2+m)+(8E+6)r$ and permits conditioning on entire
sequences of refresh flags. On $p\le4/5$ the lower numerator is
at least $-4+22/5=2/5$ when $E=2$ and at least $-5+30/5=1$ when
$E\ge3$. Thus every possible equality of optimal losses belongs to
the region where recency is certified optimal.

## Why the optimizing policies can change without adding zeros

Separate the monitoring copy probability $u$ on boundaries entering
epochs $-a+1$ through $-1$ from the traffic copy probability $p$ on
the $E$ boundaries entering epochs 0 through $E-1$. Write $R_E(u,p)$
for the optimum in this auxiliary experiment. The queue rule uses no
monitoring information and the marginal law of the first traffic mask
is stationary whatever $u$.

**Hold monitoring fixed.** Let $\delta_t$ indicate a redraw into epoch
$t$ for $0\le t<E$. Conditioning on a traffic flag sequence preserves
stationary marginals, independence of fresh masks from all past
choices, and equality of copied masks. Fix a deterministic causal held
rule $\pi$. The argument with all $\lambda_t=0$ gives
$$
 32\,\mathbb E[L_\pi-L_C\mid\delta]
 \ge -5+15\delta_0+8\sum_{t=1}^{E-1}\delta_t-\delta_1 .
$$
Indeed the initial adjustment gives $-7+15\delta_0$, the internal
redraws contribute eight each, the first copy adds $1-\delta_1$,
and the terminal adjustment gives at least one. Every flag vector
with any traffic redraw already has a positive lower bound, at least
two in these units.

Average over traffic schedules with exactly $k$ redraws. Each position
has conditional redraw probability $k/E$. Thus the coefficient
$A_{\pi,k}(u)$ of the conditional difference, in units of $1/32$,
satisfies
$$
 A_{\pi,k}(u)\ge -5+\frac{(8E+6)k}{E}>0
 \quad (1\le k\le E).
$$
For $p>0$ put $x=(1-p)/p$. Then
$$
 F(u,p)=\frac{32(R_E(u,p)-C_E(p))}{p^E}
 =\min_\pi\sum_{k=0}^E \binom Ek A_{\pi,k}(u)x^k .
$$
Between $0\le x<y$ each polynomial increases by at least
$(3E+6)(y-x)$, since $E A_{\pi,1}\ge3E+6$. The minimum of the
polynomials inherits the same increase. An arbitrary independent
private coin mixes deterministic policies and cannot improve a
minimum of expected drops.

**Now vary monitoring.** For $u_H\ge u_L$ with $u_H>0$ the stronger
monitoring process can simulate the weaker one without looking at
any unreported bit. The stationary copy-or-refresh kernel is reversible,
as seen by multiplying it by the stationary mass of the initial mask.
Conditional on the mask at $-1$, follow the monitoring chain backwards.
Retain every bit dated $-1$ whenever it arrives. Moving backwards, retain each successive
transition with probability $u_L/u_H$, independently. At the first
failure replace the entire older prefix by a fresh independent
stationary chain with copy probability $u_L$. Until that cut the
backward kernel at each step is
$$
 \frac{u_L}{u_H}K_{u_H}
 +\left(1-\frac{u_L}{u_H}\right)K_0=K_{u_L}.
$$
After the cut the remaining backward transitions already have that
kernel. Conditional on the unchanged mask at $-1$, the simulated
monitoring chain therefore has the correct law and remains independent
of future traffic innovations.

The controller can draw the cut and the replacement prefix privately
before any decision. As each dated report arrives, supply either its
original bit or the matching synthetic bit. Keep all nonnegative-date
reports unchanged. The construction never needs the unseen parts
of any retained mask. It follows that $R_E(u_H,p)\le R_E(u_L,p)$
for fixed traffic $p$. With $a=1$ the monitoring parameter has no
effect and this inequality is equality.

For $0<p_2<p_1\le1$, first lower traffic persistence from $p_1$ to
$p_2$ holding $u=p_1$ fixed. This strictly raises $F$. Then lower
$u$ to $p_2$, which cannot decrease $F$. Therefore $F(p,p)$ strictly
decreases in $p$. Each original optimum is continuous by finiteness
of the pure history policies and polynomial probabilities. At $p=1$
the fixed-rule difference is negative by the frozen calculation below,
and on $[0,4/5]$ it is positive by the drift bound. This proves a single
crossing against the fixed rule for all finite positive ages.

Finally, $Q_E\le C_E$ implies $R_E-Q_E>0$ on $[0,4/5]$, and
$Q_E=C_E$ on $[4/5,1]$ by the [queue certificate](queue-epochs.md).
Thus the same crossing and the same strict signs hold for the two
optimal classes. The argument does not assume that coefficientwise
minimizers are realized by one policy.

The [normalized comparison in Lean](../sea/odds.md) proves the rational coefficient and minimization steps. [Epochs.lean](../../lean/Causeway/Epochs.lean) instantiates them with the recency sender, arbitrary programs and a fixed monitoring seed law. The simulation between monitoring laws, real continuity and the limiting arguments are proved in this note.

## How the crossing moves when report ages change

Suppose the second age vector is componentwise at least the first.
The faster controller can delay all its reports to match the slower
calendar. If monitoring of the slower system starts earlier, the
faster controller knows its own earliest complete mask at epoch 0.
It can draw the missing older prefix conditionally by running the
stationary kernel backwards from that mask. This reconstructs the
joint distribution of every report needed by the slower controller,
and the sampled prefix is independent of subsequent traffic given the
earliest complete mask. Consequently faster reporting cannot increase
the optimal held loss at any fixed $p$. Since the queue-only optimum
is unaffected, the crossing under faster reporting is weakly lower.

## The opposite sign and the width of the transition

Subtract from both costs the common random baseline $B$ of three losses
for each all-dead epoch. Its mean is $3E/32$.

**Frozen traffic.** With no internal redraw, an all-dead mask costs the
queue class at least $3E-3$ by total storage. On a nonempty mask the
first four slots cost any causal queue rule a weighted minimum of
$20/32$ unconditionally. If it changes immediately, the nonempty masks
alone contribute $31/32$. If it stays, the first attempt at A exposes
a bad A with nonempty mass $15/32$. At least one loss follows there.
To lose just one in the first four slots the rule must change on slot
two because staying on failed A would use the sole loss and require
a further loss to leave it. At that choice B and C are indistinguishable.
The chosen one is also bad while the other is live with unconditional
mass $5/32$, forcing another loss by slot four. An exact four-slot
observation-tree check in the script gives the same value. Rule $g$
attains it, then stays on a working route. It fills all three queues
on the dead mask within six slots.

A controller seeing the frozen mask pays at least $15/32$ on nonempty
masks and stores at most $m=\min(E,3)$ packets on a dead mask. These
bounds are attained using the first live route or cycling A, B, C
on the dead mask. The frozen expected residuals in units of $1/32$
are therefore 17 for the queue class and $15-m$ for the held class.
At $p=1$ all monitoring reports agree with the frozen mask.

**Queue lower bound.** On a schedule with $N>0$ internal redraws
there are $N+1$ constant segments, counted even if a redraw repeats
a mask. A dead segment admits at most three packets, so its residual is
at least $-3$. Nonempty segments have nonnegative residual. Each segment
is dead with probability $1/32$ conditional on the flags. Since
$\mathbb E N=(E-1)r$, combining this with the frozen case gives

$$
 32(Q_E-\mathbb E B)\ge
 17-20(1-p^{E-1})-3(E-1)r.
$$

**A causal held witness.** At epoch $t$ use the first live route in
the fully reported mask from $t-a$. When that mask is dead use
$t\bmod3$ in A, B, C order. Call an epoch clean if all $a$ intervening
boundaries copied the mask. Otherwise the route is independent of the
current mask conditional on the flags. On a dirty nonempty epoch,
$d_R\le1+2b_j(z)$, giving unconditional weighted cost at most
$31+30=61$ over nonempty masks. At epoch 0 the empty initial queues
improve this to 46 by the exact stage formula.

A clean nonempty initial epoch contributes 15 in these units. Later
clean nonempty epochs lose at most one and lose zero when the previous
epoch was clean, since the installed live route is unchanged. A dirty
epoch followed by a clean epoch has probability $rp^a$. For dead
epochs the residual is always nonpositive. On the event of no redraw
across the full $E+a-1$ boundaries, dead-mask storage saves $m$. Hence

$$
 32(R_E-\mathbb E B)
 \le 15p^a+[46+61(E-1)]\,(1-p^a)
       +31(E-1)rp^a - m p^{E+a-1}.
$$

Subtract the queue lower bound and use $1-p^a\le ar$. This gives

$$
 32D_E\le -(2+m)+[a(61E-30)+54(E-1)+m(E+a-1)]r.
$$

For $a=3$ this slope is 338 at $E=2$ and $240E-138$ afterwards.
The fixed-rule comparison also has all the stated upper bounds because
$Q_E\le C_E$. These bounds are for drops with paid switches and three
slots of fixed mask dwell. A longer held review interval or shared
airtime can change the epoch inequalities.

## Existence of the two limiting costs

For either optimal class write $V_n$ for the expected loss with $n$
traffic epochs, with $V_0=0$. Concatenate an optimal $m$-epoch policy,
one intervening epoch held on A, then an optimal $n$-epoch policy
started virtually empty. Charge at most three drops for the intervening
epoch. The external mask process is stationary and action-independent.
The last block can use exactly the reports its fresh counterpart would
have received, including its monitoring window.

For the local class the virtual queue vector starts as a subset of the
actual one. The same actions preserve inclusion before and after each
exit service. For a virtual pre-service nonempty lane the corresponding
physical lane is also nonempty, so the actual queue observation tells
the virtual controller the required service result. The simulation is
causal. For both classes, an extra actual rejection can occur only when
a lane occupied solely in the actual system receives a virtual
admission. The occupancy bits then agree and will agree forever under
the common actions. There are at most three extra rejections. Thus
$$
 V_{m+n+1}\le V_m+V_n+6 .
$$
The sequence $U_j=V_{j-1}+6$ for $j\ge1$ is nonnegative and
subadditive. Dividing any large index into equal blocks and one
bounded remainder shows $U_j/j$ tends to $\inf_{k\ge1} U_k/k$.
The same limit holds for $V_j/j$. Subtracting the two class limits
and dividing the finite bounds by $E$ proves the claimed long-run
inequalities.

For either fixed queue rule, its mask, queues, route and order form a
finite Markov chain. Average expected cost also converges directly.
For its transition matrix $P$, the fixed vectors and the image of
$I-P$ intersect only at zero. Indeed, if $v=(I-P)w$ is fixed then
$n v=(I-P^n)w$ is bounded in maximum norm. Rank and nullity give the
direct sum. Averaging $P^j$ fixes the first subspace and tends to zero
on the second by telescoping, which proves convergence for any initial
distribution and any bounded one-step expected cost.

## Connected nodes

- Uses [When remembering the last exit test is optimal](queue-epochs.md)
- Uses [How many offers make a frozen report useful?](frozen.md)
- Uses [What a fixed set of redraw dates guarantees](../sea/renewal-flags.md)
- Uses [When the optimized loss gap can cross zero only once](../sea/odds.md)
- Enables [Exact crossings with delayed reports and carried packets](horizon.md)
- Enables [How often can the held policy catch up?](tail.md)
- Enables [Which reports are enough to reverse the ranking?](visibility.md)
- Enables [More deliveries with fewer attempts per delivery](efficiency.md)
- Enables [What one rare redraw can cost](../../anchors/rare.md)
- Enables [A limiting crossover for every fixed vector of positive report ages](rare-general.md)
- Enables [Finite brackets through 1,600 epochs and a hidden-date test](../oracles/rare.md)
- Enables [Four occupancy counts when all report ages agree](equal.md)
- Enables [An optimal response to isolated redraws at ages one, two and three](rare-held.md)
- Enables [A common dead-time law and different chances of winning](rare-law.md)
- Enables [How the crossing moves when reporting delays grow with the horizon](growing.md)
- Enables [A certified interval for the scaled crossing](../hybrid/bracket.md)
- Enables [An old third report can move the limiting crossing](slow.md)
- Enables [The least pooled cost of a held route at a delivery floor](held-rate.md)
- Enables [Raising the delivery floor can reverse the cost ranking](../oracles/rate.md)
- Enables [Exact attempt costs at every frozen delivery floor](rate-frozen.md)
- Enables [A limiting crossing with two fast reports and one slow report](slow-limit.md)
- Enables [Why a third report of age two already moves the crossing](slow-short.md)
- Enables [The optimal queue sender has three operating regimes](queue-rate.md)
- [Research index](../../INDEX.md)
