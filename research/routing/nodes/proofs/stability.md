---
id: "proof-stability"
title: "The held route wins more often even when recency loses fewer offers"
state: "S7"
track: "hybrid"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-rare-held", "proof-rare-local", "proof-rare-law", "hybrid-standby", "hybrid-bracket", "hybrid-rare"]
enables: ["causeway-rare", "oracle-rare-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/stability.py", "command": "python scripts/experiments/stability.py", "last_exit_code": 0}, {"path": "scripts/experiments/rare_plot.py", "command": "python scripts/experiments/rare_plot.py", "last_exit_code": 0}]}
extension_hooks: []
---

# The held route wins more often even when recency loses fewer offers

Take report ages $(1,2,3)$ and redraw probabilities $r=\gamma_E/E$ with
$0\le\gamma_E\le1/4$ and $\gamma_E\to c$. Compare any held policy within
$o(1)$ **total expected drops** of the held optimum to the queue
recency rule with initial priority A, B, C. Run them on the same masks.
Write $L_H,L_Q$ for the two realized losses and $B$ for three times
the number of all-dead epochs.

The pair $(L_H-B,L_Q-B)$ converges in total variation to the same
integer-valued law for every such held policy. The absolute first
moments converge as well. This includes exact held optimizers at the
[finite crossings](../hybrid/bracket.md). The queue rule is fixed
throughout. With [three equal unit ages](rare-law.md), even exact
held optimizers can have different strict-win probabilities.

In this limit the held policy strictly wins more often than recency
for every $0\le c\le1/4$. For instance at $c=1/8$, recency wins
less than half as often but its wins are larger. Each interval below
has width $10^{-15}$.

| Outcome | Probability | Mean offers saved given this outcome |
|---|---:|---:|
| Held wins | $(0.142398413409851,0.142398413409852)$ | $(1.007819140418395,1.007819140418396)$ |
| Tie | $(0.792760904142852,0.792760904142853)$ | $0$ |
| Recency wins | $(0.064840682447296,0.064840682447297)$ | $(2.419480380106805,2.419480380106806)$ |

Weighting the margins by the win probabilities before rounding gives
$0.013368912414309<\lim\mathbb E(L_H-L_Q)<0.013368912414310$.
Thus recency saves more offers in expectation.

At the limiting crossing $c_*$ the two expected losses agree, yet
the held policy wins about 2.39 times as often as recency.

| Outcome | Probability | Mean offers saved given this outcome |
|---|---:|---:|
| Held wins | $(0.143432063483884,0.143432063483885)$ | $(1.007203848661384,1.007203848661385)$ |
| Tie | $(0.796655177727723,0.796655177727724)$ | $0$ |
| Recency wins | $(0.059912758788391,0.059912758788392)$ | $(2.411261462231387,2.411261462231388)$ |

## The limiting experiment

Start with a stationary mask. Draw $N\sim\mathrm{Pois}(c)$ further
independent masks, counting even a repetition. Begin with A installed
and empty queues. For each controller retain its state across the
draws. Center every epoch by subtracting three on an empty mask.

* For the held controller start on the first live lane, paying one if
  A failed, or fill the queues on the empty mask for a credit of three.
  For each draw add the cost of the [isolated response](rare-held.md)
  through settlement and keep its new stable state. Use C while
  waiting on a full dead mask.
* For recency run three epochs on each mask, including the first,
  retaining installation, occupancies and the order of the last
  tests. Further copies cost zero after centering and preserve these
  data. The [script](../../scripts/experiments/stability.py) checks
  this on all $3\cdot8\cdot6\cdot8=1{,}152$ incoming configurations
  and masks by verifying a fixed point of the slot update.

Call the two sums $H,Q$. One can also keep the fraction of dead
time. Give the masks the successive spacings of $N$ ordered uniform
points on $[0,1]$, independently of their labels. This gives joint
weak convergence with the [dead fraction](rare-law.md).

## Why the same response is forced on typical paths

Use the [block comparison](rare-held.md) with the same notation.
In each block $t$ is the expected redraw count after it,
$u=\ell r$ is that count within it, $\ell$ is its length, and
$\Phi_t$ is the frozen continuation. Let $\Delta$ be the centered
block loss plus $\Phi_t$ at the end minus $\Phi_{t+u}$ at the start.
Use zero terminal charge in the last block. Near optimality and the
held limit imply
$$
 \sum_{\rm blocks}\mathbb E\Delta=o(1),\qquad
 \sum_{\rm blocks}(u^2+r)=O(E^{-1/2}).
$$
The block lower bound was conditional on the full past and private
coins. Its margins will control the probability of disagreement with
the limiting experiment. For a comparison starting on full queues, feed the actual commands
on the same reports to the comparison state. Even inferred occupancies
are functions of the reports and past commands, since the held program
receives no queue feedback. Fix $0<\delta<c$ for now.

### Strict choices when $t\ge\delta$

The two orders in the held proof have a common strict lower bound
$\eta=\delta/64$ for their value differences.

* One extra occupied lane, with mask and live installation unchanged,
  costs at least $te^{-t}/32$ more. In the continuation experiment,
  exactly one draw to the empty mask has this probability and costs
  one more, with nonnegative differences on all other paths.
* If a live installation is to be chosen after failure, every other
  live lane has continuation at least $\eta$ above the first live
  lane. Indeed its difference $U$ satisfies $U'+U\ge(15-60t)/32$.
  Integrating with factor $e^t$ gives
  $U(t)\ge e^{-t}(15t-30t^2)/32$. In particular the choice of B over
  C when only B and C work is strict, even at startup.

At full revelation of a nonempty mask a further unnecessary loss
costs at least $17/32$ after continuation. Thus a different settlement
on a nonempty mask costs at least $\eta$. On an empty mask the
timing of fills may be arbitrary, with the remaining vacancies
accounted for by $\Phi_t$.

Fix any possible interior redraw date and the three commands on the
path with no changed report. For a stable nonempty start take the
constant command, and for a full dead start allow any word. By the
1,620 plan comparisons in the held proof each genuine change of
partial response has weighted cost at least $\eta$ above the proposed
one. Indeed 1,506 comparisons have margin at least $10/32$ in
unnormalized units. Six ties in immediate cost are strict by the two
orders. In the other 108 comparisons there is exactly one plan
per starting condition and detection branch, the proposed plan
itself. The script checks this last uniqueness separately. Hence if
any redraw mask at that date would give a different partial response
or a different nonempty settlement, averaging over all masks costs
at least $\eta/32$ extra. The test includes the entire true occupancy,
since a surviving blocked packet can change the price of a later
response.

### Charging deviations before a change is seen

Fix a block's past and private coins. The actions it would take with
no redraw form a deterministic word.

On a nonempty old mask, mark the block if this word ever uses a
failed lane or switches away from a live lane. When $t\ge\delta$, also
mark an initial choice other than the first live lane if the
installation has failed. A marked block has conditional expected
$\Delta$ at least $\eta/2$ for all large $E$. Its no-redraw margin is
at least $\eta$, and the redraw probability and the possible expected
negative contribution of all redraw cases are $O(u)$. The change
from $\Phi_t$ to $\Phi_{t+u}$ is also $O(u)$.

In an unmarked block with $t\ge\delta$, call an interior date bad
if the partial response or settlement test above fails for some
redraw mask. On an empty old mask perform that test from full
queues with the original policy's commands. Its inferred occupancies
are unchanged since the reports are unchanged. Also call a date bad
on this mask if either of the following occurs.

1. The blind three-command word at that date differs from CCC.
2. Any vacancy remains just before that date on the no-redraw path.

For the first condition the [standby inequality](../hybrid/standby.md)
gives a penalty of four in weighted units for every third letter
other than C, up to a total boundary error of 11. If $m$ windows
differ from CCC, at least $(m-3)/3$ third letters differ from C.
Each letter can affect only three windows, and the first two
positions affect at most three windows in total.

For the second condition recall that replacing the initial queues
by full ones raises cost including continuation by at most the
number of initial vacancies. This comparison has slack of at least
one on a redraw to mask 7 when a vacancy persists. Indeed the
installed lane is occupied after the preceding dead epoch. Every
command therefore loses one on mask 7 in both systems, and all
queues clear. Every vacancy still present at the date escaped the
extra rejection that was allowed for it. The two systems henceforth
have identical queues and use the same commands. The script checks
all 27 partially full configurations and commands for this step.
Mask 7 has weight one, giving at least one unit of weighted slack
per such date.

### Summing the margins

Let $A$ indicate a marked block. Let $J$ count the bad interior
dates, taking $J=0$ on marked blocks or at $t<\delta$. Let $F$ indicate
that this is the last block, its old mask is empty and the no-redraw
path ends with vacancies. In this case using zero terminal charge
instead of $\Phi_0$ costs at least one on that path. The block
comparison with the margins retained gives
$$
 \mathbb E[\Delta\mid\text{past, coins}]
 \ge \frac{\eta}{2}A+\frac{\eta}{32}r(1-r)^{\ell-1}J
      +(1-r)^\ell F-O(u^2+r).
$$
Indeed the response margin is added to the best price for each word.
The vacancy slack is added in comparing to full queues. The standby
penalty is summed over consecutive dates with equal weight
$r(1-r)^{\ell-1}$, so its boundary errors cost $O(r)$. Each bad date
has at least one of these penalties. As in the held proof, multiple
redraws and single edge redraws cost $O(u^2+r)$ in the lower bound.

Consequently the probability of any marked block, a single redraw
on a bad date in its block, or a last block with $F=1$ and no redraw
tends to zero. Multiple redraws within a block and single edge redraws
also have vanishing total probability. Blocks with $t<\delta$ contain
a redraw with probability at most $\delta+O(E^{-1/2})$ in total.

## From good blocks to the joint law

Couple with the proposed experiment using the actual mask just before
traffic and every redraw into a traffic epoch. For now its redraw
count is $N_E\sim\mathrm{Bin}(E,r)$. Outside the exceptional events
just bounded, the first block has $t\ge\delta$ and the correct
initial choice. Track the accumulated centered held cost plus
$\Phi_0$ of the actual state. Its initial value is the stated frozen
cost, including the credit for all initial dead vacancies.

On a block with no redraw this adjusted sum stays constant. On a
nonempty mask the live installation and all occupied lanes agree
with the experiment after settlement. On an empty mask the adjustment
telescopes regardless of when vacancies are filled. Before any
interior redraw out of that mask the queues are full and the blind
word is CCC. The previous installation then has no effect. The
verified response adds exactly the proposed event cost to the
adjusted sum. On a new nonempty mask it also reproduces the complete
stable state. This proves the comparison inductively, allowing
different physical occupancies only while the mask is empty.
The tail with $t<\delta$ needs no new choice between live lanes,
since there are no redraws there and the earlier installation is
already live on any nonempty mask. At the final boundary the
adjustment vanishes, by the test for $F$ on an empty mask.
Recency also agrees exactly since every segment has at least three
epochs. Letting $\delta\downarrow0$ gives agreement in probability.
For $c=0$ there is no redraw with probability tending to one. On
that event any excess over the frozen minimum is a nonnegative
integer, whose expectation on the event tends to zero by near
optimality and the storage lower bound on the complement.

The count $N_E$ converges in total variation to $N$, by pointwise
convergence of masses and bounded means. The common mask kernel
therefore gives total variation convergence of the centered pair.
Conditional on the count, the redraw boundaries form a uniform
subset. Their scaled positions converge to the ordered uniform
points used above.

Agreement also holds in mean absolute error in this coupling.
Recency and the experiment are bounded in absolute centered cost
by a constant times $1+N_E$, with bounded second moments. The held
policy is bounded below by $-3(1+N_E)$ by storage. Hence the negative
part of its difference from the experiment tends to zero in mean.
The signed mean tends to zero by near optimality and the formula
for $R(c)$, so the positive part does too. This justifies conditional
mean winning margins whenever the corresponding probability is
positive.

## Counting strict wins

The script propagates the two settled states and their integer cost
difference under each possible fresh mask. Conditional on $n$ redraws
the first three rows have these numerators with denominator $32^{n+1}$.

| $n$ | Held wins | Tie | Recency wins |
|---:|---:|---:|---:|
| 0 | 5 | 27 | 0 |
| 1 | 40 | 433 | 551 |
| 2 | 920 | 7,014 | 24,834 |

At larger counts the conditional difference of win probabilities is
at least $-1$. Since $\sum_{n\ge3}(1/4)^n/n!\le1/360$, the limiting
difference on the whole interval satisfies
$$
 \Pr(H<Q)-\Pr(Q<H)
 \ge\frac34\left(\frac5{32}-\frac{511}{4\cdot1024}
 -\frac{23914}{32\cdot32768}-\frac1{360}\right)>\frac1{250}.
$$

For both probability tables use weights $c^n/n!$ through $K=14$ and
normalize by their sum, allowing a tail at most
$T_K=c^{K+1}/((K+1)!(1-c/(K+2)))$. The absolute difference of costs
is at most $1+13n$. Each held event costs between $-3$ and 10 and
each recency event between $-3$ and 9. The omitted weighted margins
are thus at most $T_K+13cT_{K-1}$. Divide the margin bounds by the
corresponding win mass bounds. At $c_*$ evaluate each nonnegative
sum at both ends of the [crossing interval](../hybrid/bracket.md)
before division. The script cross-checks the net
expectation against the [held](rare-held.md) and
[recency](rare-local.md) limiting formulas.

The fixed queue priority matters here. Starting with A, C, B is
equally optimal in expectation by symmetry. The script gives held
win numerators $5,95,1685$ against this order for zero, one and two
redraws. For $0<c\le1/4$ this increases the limiting held win
probability by at least
$e^{-c}c(55/1024-1/90)>0$, since
$\sum_{n\ge3}c^n/n!\le c/90$. Thus the joint law can still change
when a different optimal queue rule is used.

## A rate of convergence for paired outcomes

The argument also gives a uniform bound. Write $\epsilon_E$ for the
held policy's excess expected total losses. The total variation distance
to the limiting centered pair at $c$ is

$$
 O\big(\sqrt{\epsilon_E}+E^{-1/4}+|\gamma_E-c|\big).
$$

To see this, use $\delta=\sqrt{\epsilon_E+E^{-1/2}}$ when this
quantity is small. If $\gamma_E\ge2\delta$, the first block has
$t\ge\delta$ for large $E$. The $O(E^{-1/2})$ cost on marked
blocks is $o(\delta)$, so the same conditional margin applies
uniformly. Summing the block bounds, the total expected excess
including the block errors is $O(\epsilon_E+E^{-1/2})$ by the
[finite estimate](../hybrid/rare.md). Dividing by the strict
margin and including the final suffix costs $O(\delta)$ in
disagreement probability. If $\gamma_E<2\delta$, any redraw into
traffic has probability at most $2\delta$. On the complement the
expected excess over the frozen minimum, weighted by the probability
of that event, is $O(\epsilon_E+\gamma_E)$ by the same estimate,
continuity with bounded derivative at zero, and storage on paths
with a redraw. An integer excess of zero gives the frozen centered
pair. This again costs $O(\delta)$. Finally couple the binomial count
to Poisson at $\gamma_E$ with error $O(1/E)$ by the [per-boundary
coupling](rare-law.md), and add independent Poisson points to the
smaller of $\gamma_E,c$ at cost at most $|\gamma_E-c|$.

[The paired plot](../../rare.svg) uses [rare_plot.py](../../scripts/experiments/rare_plot.py)
to evaluate 51 points on each curve. A saved packet contributes only
on a strict win. For example, if $Q>H$, the held curve on the right
receives $Q-H$ and the local curve receives zero. Their difference
is the average delivery advantage. The script checks this identity
against the two mean formulas up to the bounded Poisson tail.

## Connected nodes

- Uses [An optimal response to isolated redraws at ages one, two and three](rare-held.md)
- Uses [Exact queue loss and its limit under rare redraws](rare-local.md)
- Uses [A common dead-time law and different chances of winning](rare-law.md)
- Uses [Why waiting on C minimizes the mean cost of leaving a dead mask](../hybrid/standby.md)
- Uses [A certified interval for the scaled crossing](../hybrid/bracket.md)
- Uses [A finite error bound from all 1,470 action comparisons](../hybrid/rare.md)
- Enables [When can a local sender lose more often and still deliver more?](../../causeways/rare.md)
- Enables [Independent replay and proof boundaries for the fifth cycle](../oracles/rare-audit.md)
- [Research index](../../INDEX.md)
