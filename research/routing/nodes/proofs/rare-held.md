---
id: "proof-rare-held"
title: "An optimal response to isolated redraws at ages one, two and three"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-segments", "hybrid-standby", "anchor-rare"]
enables: ["hybrid-bracket", "hybrid-rare", "proof-stability", "causeway-rare", "oracle-rare-audit", "proof-slow-short"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/rare_held.py", "command": "python scripts/experiments/rare_held.py", "last_exit_code": 0}]}
extension_hooks: []
---

# An optimal response to isolated redraws at ages one, two and three

Use the [three-relay traffic model](segments.md) with report ages
$(1,2,3)$ in A, B, C order. Put $r=1-p=c/E$. Uniformly on
$0\le c\le1/4$, the minimum held loss satisfies
$$
 R_E(1-c/E)-3E/32=R(c)+O(E^{-1/2}),
$$
where
$$
\begin{aligned}
32R(c)={}&12+\frac{184469}{2992}c
  +\frac{55}{27}(1-e^{-27c/32})\\
 &-\frac{570}{121}(1-e^{-11c/16})
  -\frac{345}{289}(1-e^{-17c/32}).
\end{aligned}
$$
One response rule attains this limit throughout the interval. It sometimes
changes a route before learning whether that route failed. On an
all-dead mask, after filling the queues, it can wait on C.

All finite checks below are integer or rational calculations in
[rare_held.py](../../scripts/experiments/rare_held.py). The comparison
allows policies with the entire report and action history.

## Stable states and the response rule

Use bits $1,2,4$ for A, B, C. Let $z$ be the last mask, $q$ the
occupied lanes after that epoch and $i$ the installed lane.
Always $q\cap z=\varnothing$. Center the loss of each epoch by
subtracting three when its mask is empty. A command $j$ on mask $y$
leaves queues $(q\cup\{j\})\setminus y$ and installs $j$.
With a live target, a switch loses one offer and a stay loses
$\mathbf1_{j\in q}$. A dead target costs $2+\mathbf1_{j\in q}$
before centering. Thus on an empty mask the centered loss is minus
the increase in occupancy.

Keep all 27 triples $(z,q,i)$ with $i\in z$ and $q\cap z=\varnothing$.
Add one state $D$ for an empty mask with all queues full. Its installed
lane is immaterial because the first command incurs the same loss
and has the same effect from any installation. These are the
28 stable states.

On a constant nonempty mask, retain a live installation, or choose
the first live lane in A, B, C order. On a constant empty mask, use
A, B, C and then C. For now suppose one redraw from $z$ to $y$ occurs
after settling. Until any changed bit is reported, keep the installed
live lane or wait on C in $D$. If $y=z$ there is no indication and
no centered cost. Otherwise let $m$ be the first differing position
in A, B, C order, numbered from one. At the first indication, exactly
$m$ epochs under $y$ have already elapsed. Its date identifies the
redraw epoch in this experiment. The first $m$ bits of $y$ are known.
One more bit is revealed at each following decision until all are known.

At each partial prefix after detection use the first applicable rule.

1. Keep the installed lane if confirmed live.
2. Choose the first known live lane if one exists.
3. Keep the installed lane if its bit is still unknown.
4. Choose the first unknown lane.

At full revelation, settle as on a constant mask. For instance,
if B was live and A was dead, learning that A is now live sends
traffic to A before B's report arrives. In the opposite direction,
if A fails and C is installed, retain C until at least B is reported.

## A continuation value for the proposed rule

For each stable state $s$, sum the centered loss of this response
through settlement with redraw weights $(1,5,5,5,5,5,5,1)$ in
increasing mask order. Call the sum $g_s$. Let $P_{su}$ be the sum
of weights leading from $s$ to stable state $u$. These are integers
and each row of $P$ sums to 32. The script replays three slots per
hold. After three holds it charges the switch, if needed, on a
nonempty mask or subtracts the vacancies still to be filled on an
empty mask. It includes a repeated draw of $z$.

Define the column $V$ by
$$
 V(0)=0,\qquad V'(t)=G(t)-V(t),\qquad
 G(t)=\frac{g+PV(t)}{32}.
$$
Here $t$ measures expected remaining redraws. We will justify this
equation for the optimum by comparison on short blocks.
The script gives $52\le g_s\le112$. Since $e^{(P/32-I)u}$ is
stochastic by the exponential series,
$$
 V(t)=\int_0^t e^{(P/32-I)u}g/32\,du,\qquad
 \operatorname{span}V(t)\le60t/32\le15/32 .
$$

Two orders resolve ties in the response costs.

* For fixed $z,i$, enlarging $q$ cannot decrease $V$. The commands
  are independent of $q$. Under common masks and commands the larger
  queues stay larger by inclusion. Every extra rejection due to a
  discrepancy erases that discrepancy. The same order holds through
  filling an empty mask. Thus the total centered cost over any number
  of redraws is monotone in $q$. Averaging over a Poisson number of
  redraws of mean $t$ gives $V(t)$, as follows by expanding the
  integral. Strict inclusion gives strict increase for $t>0$ since
  a single redraw to the empty mask then saves fewer offers in storage.
* For fixed $z,q$, the first live lane $f$ minimizes $V(t)$ among
  live installations. The script checks $g_{z,q,j}-g_{z,q,f}\ge15$
  for every other live $j$. For the corresponding difference $U$ of
  continuation values, $U(0)=0$ and
  $U'+U\ge15/32-\operatorname{span}V(t)\ge0$.
  The lower bound $(15-60t)/32$ is positive for $t<1/4$, giving
  $U(t)>0$ for every $t>0$ in our interval.

Extend $V$ to an arbitrary boundary state by
$$
 \Phi_t(z,q,i)=
 \begin{cases}
 |q|-3+V_D(t),&z=0,\\
 \mathbf1_{i\notin z}+V_{z,q,j}(t),&z\ne0,
 \end{cases}
$$
where $j=i$ if live and otherwise $j=f$. For a frozen segment of
at least three epochs, the minimum centered loss plus $\Phi_t$ at
the end equals $\Phi_t$ at the start. For $z=0$ this telescopes.
For $z\ne0$, choosing a live lane immediately and keeping it costs
the indicated minimum with this choice of $j$. Any path with at
least one extra loss cannot save that much in continuation, by the
span bound. The same statement holds with zero terminal charge at
$t=0$, since all vacancies on the empty mask can then be filled.
These facts also justify the settlement charges after revelation.

## Checking every partial response

Fix the commands before detection and allow arbitrary choices once
a changed bit arrives. At $m=1$ there are $3^3=27$ plans, one first
decision and a second decision for each value of B. At $m=2$ there
are three plans, and at $m=3$ only settlement remains. The first
changed position and the old mask determine the revealed prefix.
For each plan sum over all compatible $y$ before comparing costs.
The weight of $y$ is its original redraw weight, with no need to
normalize within a branch.

For a competing plan let $d$ be its excess weighted immediate cost
including settlement, and $M$ the weight on which its settled state
differs. Its excess including continuation is at least
$d-15M/32$. The check uses 27 nonempty starting states with constant
blind commands and all 27 possible three-command words in $D$.

| Comparison | Plans |
|---|---:|
| $32d-15M\ge10$ | 1,506 |
| Same immediate cost and same destinations | 108 |
| $d=0$, only extra occupied lanes in the changed destinations | 4 |
| $d=0$, only B installed in place of A when both are live | 2 |

The last two rows follow from the two orders above. This proves
optimality of the partial response for each blind word separately.
The six ties in immediate cost explain why the settlement state matters.

## Waiting on an empty mask

While all queues are full and dead, a controller can reposition every
epoch at zero centered cost. For a possible redraw date take the
three consecutive commands $X,Y,Z$ it would make if no change were
reported. Only the first $m$ are used blind. Let $b(XYZ)$ be the
weighted event cost after the optimal partial response. All 27 words
give the same destination weights, the row $P_D$. Indeed the first
changed bit is the first live lane. Every live queue has already
cleared and every dead one remains full.

Although $b(ABC)=91$ and $b(CCC)=102$, the overlapping words obey
$$
 b(XYZ)-102\ \ge\ h(YZ)-h(XY),\qquad
 h(BC)=-11,\quad h(CC)=-6,
$$
with $h=0$ on all other pairs. Equality holds only at ABC, ACC and
CCC. The script and the [standby calculation](../hybrid/standby.md)
check that one can even add $4\mathbf1_{Z\ne C}$ on the right.
Thus the sum over consecutive possible dates can improve on waiting
at C by at most 11 in these units, independently of how many dates
there are. Waiting at C attains the minimum mean cost.

If the initial dead queues are only partly full, compare with full
queues under exactly the same reports and commands. The full system
can incur at most one extra rejection per initially missing packet.
If some discrepancies remain at the end, their number also bounds
the increase in $\Phi_t$ there, by the empty-mask formula or the span
bound. Each discrepancy paid for by an extra rejection is already
gone. Thus the total increase including continuation is at most
$3-|q|$. This allows a lower bound from $D$ even when a controller
delays filling vacancies.

## Passing from one redraw to the optimal traffic cost

Partition the $E$ traffic epochs into $\lfloor\sqrt E\rfloor$ blocks
of lengths differing by at most one. In a block of length $\ell$,
let $t$ equal $r$ times the number of epochs after the block and put
$u=\ell r$. Charge the centered block loss plus $\Phi_t$ at its end.
Use zero terminal charge in the last block. We compare this charge
to $\Phi_{t+u}$ at the start.

An interior redraw leaves at least three epochs before it in the
block and at least six starting with it. The probability of no
redraw is $1-u+O(u^2)$. Exactly one interior redraw and no others
has probability $u+O(u^2+r)$, with each such date having the same
weight $rp^{\ell-1}$. All other cases have
$\mathbb E[(N+1)\mathbf1_{\rm other}]=O(u^2+r)$ where $N$ counts
redraws in the block. This follows from the factorial second moment
of $N$ for two or more redraws, and the bounded number of edge dates
for a single redraw. On any path the centered loss is at least
$-3(N+1)$ by storage on each constant segment. Continuations are
bounded uniformly. These estimates hold conditionally on the past.

### Lower bound

Fix the past, including the true boundary state and
private coins. The controller's actions along a path with no redraw
in the block are now determined. Past reports still due are fixed
and convey no information on a fresh mask. On a nonempty old mask,
unless this path chooses a live lane immediately and keeps it, its
cost on no redraw exceeds $\Phi_t$ at the start by at least $17/32$.
It has at least one extra loss and can save at most $15/32$ in
continuation. The probability of a redraw tends uniformly to zero,
and the preceding lower bound on all other paths shows that this
fixed excess suffices for comparison to $\Phi_{t+u}$ for large $E$.

Otherwise let $s$ be the stable state chosen on that path and $b$
the initial cost, zero or one. On one interior redraw, the same
commands must persist until the first changed report. After that the
plan comparison applies, with at least three epochs for settlement
after the first three holds. Thus the expected block charge is at
least
$$
 b+(1-u)V_s(t)+uG_s(t)-O(u^2+r)
 =b+V_s(t+u)-O(u^2+r)
 \ge \Phi_{t+u}(z,q,i)-O(u^2+r).
$$
The equality uses the defining equation and bounded second
derivatives on the interval.

On an empty old mask compare first to full queues. With no redraw the
charge there is $V_D(t)$. For a single interior redraw the command
word is taken from the no-redraw path. Its excess over $G_D(t)$ is
bounded below by the successive difference of $h$ divided by 32.
The equally weighted dates telescope, giving a total error $O(r)$.
Subtract $3-|q|$ for the comparison to the actual queues. The same
block bound follows.

### Causal upper bound

At a block start use the latest complete
mask, dated three epochs earlier, as the estimate of the preceding
mask. Until a date in this block becomes complete use that estimate,
then use the latest complete mask. On this sequence of estimates
apply the frozen choice, starting A, B, C on each run of empty
estimates and keeping C thereafter. Restart this count at each block.

Override this choice when a date in the current block has a changed
bit already reported but is still incomplete. Identify a change by
comparing the bit with its previous dated value, already received.
Use the newest such date and apply the rule for the known prefix at that
date with the actual installed lane. This uses no service observations
or redraw flags. When the estimate at the start is correct, on no
redraw or one interior redraw it implements exactly the proposed
settlement and response. In particular the initial empty-mask run
has filled all queues before any interior redraw. The block comparison
therefore gives equality up to $O(u^2+r)$, since the chosen frozen
lane minimizes the continuation also at $t+u$.

As a separate check, the script feeds only the installed lane and
the stream of complete and partial reports to this policy. It
compares the centered cost and final state with the one-redraw
calculation for all 81 admissible starting triples, all eight redraw
masks and three through six preceding epochs, for 2,592 comparisons.

On arbitrary paths this policy has absolute centered block loss at
most a constant times $N+1$. After six consecutive epochs of one
mask, the estimates are correct, there is no pending change from
that run and the commands have settled. Only a bounded prefix of
each segment can cost anything. The initial estimate can be wrong
only if one of two preceding boundaries redrew, with probability at
most $2r$, independently of this block's flags. Its expected extra
contribution is therefore $O(r)$ even without conditioning on the
past.

Summing the comparisons cancels the intermediate charges. The total
error is $O(E^{-1/2})$ uniformly as claimed. Initially the previous
mask has the stationary law, the queues are empty and A is installed.
The mean starting charge is
$$
 R(c)=\frac{12+\alpha V(c)}{32},
$$
where $\alpha$ puts each nonempty mask's weight on its state with
empty queues and the first live lane installed, and the remaining
weight on $D$. The 12 is 15 for nonempty masks missing A minus three
vacancies on the empty mask.

## Reducing the matrix to the formula

Put $a_k=\alpha P^k g/32$. The script checks
$$
 b=\alpha(P-32I)(P-5I)(P-10I)(P-15I),\quad bP=5b,\quad bg=0.
$$
Hence $a_k$ obeys the order-four recurrence with roots $32,5,10,15$.
Checking the first four terms gives, for every $k\ge0$,
$$
 a_k=\frac{184469}{2992}32^k+\frac{55}{32}5^k
      -\frac{570}{176}10^k-\frac{345}{544}15^k .
$$
Indeed the four terms are $119/2,15517/8,1003363/16,16120933/8$.
Substitute into
$32R'(c)=e^{-c}\sum_{k\ge0}a_k(c/32)^k/k!$ and integrate from
$32R(0)=12$. This gives the stated formula. The script's
`limit(c,n)` encloses it at rational arguments using consecutive
alternating sums through orders $n,n+1$ for each exponential.

## Connected nodes

- Uses [One crossing at every horizon of at least two epochs](segments.md)
- Uses [Why waiting on C minimizes the mean cost of leaving a dead mask](../hybrid/standby.md)
- Uses [What one rare redraw can cost](../../anchors/rare.md)
- Enables [A certified interval for the scaled crossing](../hybrid/bracket.md)
- Enables [A finite error bound from all 1,470 action comparisons](../hybrid/rare.md)
- Enables [The held route wins more often even when recency loses fewer offers](stability.md)
- Enables [When can a local sender lose more often and still deliver more?](../../causeways/rare.md)
- Enables [Independent replay and proof boundaries for the fifth cycle](../oracles/rare-audit.md)
- Enables [Why a third report of age two already moves the crossing](slow-short.md)
- [Research index](../../INDEX.md)
