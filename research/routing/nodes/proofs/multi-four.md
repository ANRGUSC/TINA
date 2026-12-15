---
id: "proof-multi-four"
title: "When to try the fourth relay"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-multi-uniform", "proof-spare-frontier", "proof-matching-queue", "proof-multi-twin"]
enables: ["proof-multi-cross", "oracle-multi-return", "proof-multi-complete", "causeway-multi"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/multi_four.py", "command": "python scripts/experiments/multi_four.py", "last_exit_code": 0}]}
extension_hooks: []
---

# When to try the fourth relay

On $K_{2,4}$ **six slots** first make it worthwhile to depart from the
line between full searches on three and four relays. At **ten slots**
the fourth relay helps even below the three-relay capacity $11/8$.
At **145 slots** some rates require testing two previously working
labels in separate slots after both sources wait on opening.

Use the [matching queue](matching-queue.md) with free changes, optional
idling, mandatory retries and no redraw announcements. Each common
draw gives four independent fair bits. Take $r\to0$ and $Er\to\infty$
at fixed integer $b\ge2$. Use expected deliveries $y$ and attempts
$t$ per slot including terminal recovery. Write $f=t-2y$.
The rules below never send to an occupied relay, so their $f$ counts
all failed exit attempts.

## Exact lower boundary

Start with the line from the origin to $A$. Then follow the indicated
vertices in order. Each entry $(a,c,f)$ in the second table means
**$(y,f)=(a-c/b,f)$**. At a positive limiting floor $\rho$ interpolate
$f$ at $\rho$ and pay $2+f/\rho$ attempts per delivery. A single
initial random choice of the two neighboring rules attains this price.
Above $13/8$ the floor is impossible.

| Slots $b$ | Vertices from rate one through capacity |
|---|---|
| $2$–$5$ | $A,D,J$ |
| $6$–$9$ | $A,D,E,I,J$ |
| $10$ | $A,B,C,G,I,J$ |
| $11$–$144$ | $A,B,C,G,H,I,J$ |
| $145$ and above | $A,B,C,F,G,H,I,J$ |

| Rule | $a$ | $c$ | $f$ | $k_2$ | $k_3$ | $w_3$ | $w_4$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $A$ | $1$ | $0$ | $1$ | 0 | 0 | 1 | 2 |
| $B$ | $31/24$ | $35/64$ | $83/64$ | 1 | 0 | 1 | 2 |
| $C$ | $11/8$ | $41/64$ | $89/64$ | 2 | 0 | 1 | 2 |
| $D$ | $11/8$ | $0$ | $83/56$ | 2 | 0 | 0 | 1 |
| $E$ | $353/224$ | $1401/3584$ | $42311/25088$ | 2 | 2 | 0 | 1 |
| $F$ | $353/224$ | $3793/3584$ | $725/448$ | 2 | 2 | 1 | 3 |
| $G$ | $5621/3536$ | $25049/28288$ | $46265/28288$ | 2 | 2 | 1 | 2 |
| $H$ | $13/8$ | $119/128$ | $215/128$ | 2 | 3 | 1 | 2 |
| $I$ | $13/8$ | $115/256$ | $3133/1792$ | 2 | 3 | 0 | 1 |
| $J$ | $13/8$ | $0$ | $1377/728$ | 2 | 3 | 0 | 0 |

### Reading the rules

Remember every resident and at most two working labels. Keep a fixed
label order for ties. Every resident attempts its exit in every slot,
even if both sources wait.

* **Start or restart.** Start by testing a pair. Restart on the first
  observed difference from the planned results, retaining all labels
  tested in this epoch with their observed outcomes. Forget the rest.
  With $n$ distinct tests and $h$ failures, continue probing if $n<2$,
  if $n=2$ and $1\le h\le k_2$, or if $n=3$ and $2\le h\le k_3$.
  Probe one new label at a time alongside known working labels that
  fit. On stopping, use up to two working labels for the rest of the
  epoch. If a probe is still due at the boundary, finish the search
  before resuming the normal opener at the next boundary. This can
  happen for $J$ at $b=2$.
* **Normal epoch.** Let $n$ now count remembered labels, including $h$
  residents. Serve the $l=n-h$ remembered working labels throughout,
  subject to this opening delay. With two labels there is no delay.
  With three or four, omit up to $w_n$ working labels in slot one
  and restore them in slot two. The sole exception is $w_4=3$ with
  two working labels. Then send to neither in slot one, to one in
  slot two and to both from slot three. Restart immediately after a
  differing result, even during the delay. On a complete match retain
  the same memory.

The cutoff $k_3=2$ tries the fourth after two failures and stops after
three. There is an important qualification. If three residents and
one worker were remembered, and the residents all retry and fail on
opening, a silent redraw looks just like a copy. The delayed worker
must return in slot two under $E,F,G$, even though an observed change
leading to three failures would have stopped the search.

For a sharper example, start with two residents and two workers under
$F$ or $G$. If both retries fail, $G$ sends to both old workers at once
in slot two. Rule $F$ tests one first. A failure reveals a redraw and
leaves three failures, sparing the last probe. A success keeps the
fourth test due. Thus $F$ gives up one send on a copy to gain a
stopping opportunity on a draw.

## Two comparisons

Through $11/8$ the [best three-label rule](spare-frontier.md) remains
optimal everywhere for $b\le9$. For $b\ge10$ it remains optimal
exactly through $y_C=11/8-41/(64b)$. On $(y_C,11/8]$ it loses
strictly. For example the saving in $f$ at $11/8$ and ten slots is
$9061/1004136$. Above $11/8$ the line $D,J$ is strictly beaten at
every interior point from six slots onward. At $b=10$ the points
$H$ and $E$ lie on the edge $G,I$.

| Slots | Price at $5/4$ | Price at $3/2$ | Mix at $3/2$ |
|---:|---:|---:|---|
| 3 | $107/35$ | $853/273$ | $D,J$ |
| 9 | $107/35$ | $110081/35553$ | $D,E$ |
| 10 | $1083/355$ | $332375/107586$ | $C,G$ |
| 17 | $12827/4235$ | $294641/96297$ | $C,G$ |
| 18 | $4556/1505$ | $208661/68246$ | $C,G$ |

At $5/4$ the fourth relay never helps. At $3/2$ the saving over the
$D,J$ line at ten slots is $344161/6526884$ attempts per slot.
At the support $\lambda=63/50$ and $b=10$, the best single group
of two sources scores $\lambda y-f=67/256$ with or without its
fourth label. By contrast, [two separate groups on one clock](multi-twin.md)
can exceed twice this score by sharing observations.

## Independent price at capacity

The [full-search argument](multi-uniform.md) forces an opener of size
$\min(4,h+2)$ at capacity. Continue until two successes or exhaustion.
For $h=0,1,\ge2$ the fresh transition to $0,1,2,3,4$ failures has
respective counts out of 16
$$
 \begin{pmatrix}
 4&4&3&4&1\\
 2&6&3&4&1\\
 1&4&6&4&1
 \end{pmatrix}.
$$
The invariant probabilities are
$(9/91,2/7,63/208,1/4,1/16)$. Their mean failure count is $1377/728$.
Every additional probe can only increase the failure count in the
ordered-word coupling, proving minimality independently of the edge
certificates.

## A rational certificate for all epoch lengths

Use the [two-count reduction](multi-uniform.md), which covers all
history-dependent policies including partial and empty matchings.
The states are true counts $(h,l)$ of failed and live marks, now
allowing $l>2$. A hold has an increasing string $z$ of cumulative
working labels tested, chosen from $0,1,2$ up to $\min(l,2)$.
There are 59 hold rows and 10 probe rows on the 15 states. At $b=2$
the six strings $012$ are physically unavailable. Keeping their
formally extrapolated inequalities strengthens the check.

Each row has duration $d$, vector reward $R$ and transition $P$.
Probes have $d=0$, zero reward and one fair test. Holds have $d=1$,
reward
$$
 R=\left(z_{\rm last},\ \sum_i(z_{\rm last}-z_i),\ h\right),
$$
and the fresh transition (2) of the reduction. In detail, begin with
$h+z_1$ fair tests. For each successive $j,k$ in the string, replace
mass $2^{-(h+j)}$ at $(h,j)$ by the distribution after $k-j$ more
fair tests. This is the entire correction for unchanged outcomes.

For each rule choose the probe row exactly at its cutoffs and below
two tests. Otherwise use its opening string with $l$ truncated to two.
Compute a vector gain $p$ and state biases $U$ from
$$
       d p+U=R+P U,\qquad U(0,0)=0.                          \tag{1}
$$
The 16 equations with three right sides give the table's $p=(a,c,f)$.
The packet rule realizes these rows. On a complete match it tests all
remembered labels. Surplus live marks give identical holding rows
and identical biases after truncation. On a discrepancy it continues
from the observed fresh tests. An all-live fresh mask returns every
rule to two remembered workers. Startup and the final drain disappear
in the limit by the general reduction.

Here is a short reproducible sign test for the converse. Write $x=1/b$
and take successive letters $i,j$ of one boundary. Set
$$
 L=f_j-f_i,\qquad C=(a_j-a_i)-x(c_j-c_i),\qquad
 S(a,c,f)=L(a-xc)-Cf .
$$
Check the supporting inequality $Ly-Cf\le g$ with $g=S(p_j)=S(p_i)$.
At each endpoint of the indicated interval in $x$, take $v=S(U)$
from (1) for the **right** rule $j$. Two harmless variations concern
its unreachable four-label states. At $b=2$ use $w_4=0$ for $D$.
At $b=144,145$ and $x=0$ use $w_4=3$ for $B,C$. These choices leave
their gains unchanged. For all 69 rows the test is
$$
              d g+v(h,l)-S(R)-P v\ge0.                     \tag{2}
$$
Use both finite ends of each range, and $x=0$ for the unbounded end.
Both $S(R)$ and $g$ are affine in $x$. Interpolating the endpoint
biases preserves every inequality, even when their defining rules
differ off the reachable states. The signs $C>0$ and increasing edge
slopes $L/C$ follow by the same endpoint checks after cross
multiplication, allowing equality at $x=0$. The line $f=y$ up to
rate one follows from the [matching identity](matching-queue.md).
This proves every edge. The convex boundary through zero also makes
the price nondecreasing with the required rate.

## Why a third slot becomes necessary

For $b\ge145$ test the old chord $C,G$ in (2), taking $U$ from $G$.
The only violation is $z=012$ at $(h,l)=(2,2)$, with deficit
$$
          \frac{3(16b-2309)}{28288b}.
$$
The signs at $b=145$ and $x=0$ suffice as before. Thus if this one
opening is excluded, the old chord is optimal between its endpoints.
This restriction concerns the hypothetical copy, including schedules
that compress to $012$ by moving repetitions. A policy exposing all
its distinct old labels by slot two satisfies it. At $y_F$, allowing
the third slot saves exactly
$$
 f_{CG}(y_F)-f_F=\frac{681(16b-2309)}{3584(2024b-2309)}>0.
$$
The breakpoint $2309/16$ lies strictly between 144 and 145. Similarly
the collinearity of $D,E,J$ and $D,I,J$ occurs at $149/29$, giving
the six-slot change. These signs alone would not exclude other
policies. Inequality (2) does.

Run [multi_four.py](../../scripts/experiments/multi_four.py) with
Python 3. It checks 43 endpoint certificates with exact fractions,
compares explicit and compact action maxima, verifies the separate
capacity calculation and replays 40,768 labelled fresh-mask and
following-copy pairs. The replay includes startup, mandatory retries,
probe overruns and the terminal drain.

## Connected nodes

- Uses [Two counts price every complete matching graph](multi-uniform.md)
- Uses [Exact delivery and transmission cost on a circuit with one spare relay](spare-frontier.md)
- Uses [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Uses [The value of a third automatic retry on a shared clock](multi-twin.md)
- Enables [A joint advantage before one mean redraw interval on any matching graph](multi-cross.md)
- Enables [Does a silent redraw reveal too much to the optimizer?](../oracles/multi-return.md)
- Enables [An exact price calculator for any complete matching graph](multi-complete.md)
- Enables [Can a retry on one route save attempts on a different route?](../../causeways/multi.md)
- [Research index](../../INDEX.md)
