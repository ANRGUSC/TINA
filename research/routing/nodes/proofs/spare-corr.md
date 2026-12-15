---
id: "proof-spare-corr"
title: "When do fair but correlated exits cost less than three attempts?"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-matching-queue", "anchor-spare"]
enables: ["causeway-spare"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/spare_corr.py", "command": "python scripts/experiments/spare_corr.py", "last_exit_code": 0}]}
extension_hooks: []
---

# When do fair but correlated exits cost less than three attempts?

**On a graph of two jointly matchable relays, the price at a total
floor of $1/2$ falls below three exactly when the absolute correlation
exceeds $1/b$.** With three relays even weak pairwise correlations can
hide a decisive observation. At two slots per epoch, a uniform draw
from the six nonconstant masks costs exactly $38/13$ at floor one.

Use the [queue matching model](matching-queue.md) with free route
changes, fixed $b\ge2$, $r\to0$, $Er\to\infty$ and $H=bE$. Each redraw
is independent of the past but its live set has any fixed law with
fair marginals. Write $y=\mathbb EY/H$, $t=\mathbb ET/H$ and
$f=t-2y$. By the packet ledger $Hf$ is the expected sum of failed
exit attempts and first-hop rejections. We minimize $t/y$ at a
positive total floor. A fixed matching of size $m$ serves $m/2$ at
price three under every such law.

## A posterior cutoff on every graph

Let $P$ be the highest conditional probability that an exit works
given outcomes of any subset of the other exits on a fresh draw.
Use only events of positive probability. If
$$
 P\le \frac{1+1/b}{2},
$$
the cheapest price is three at every floor through half the maximum
matching size. The bound below even allows a redraw signal after
the first slot.

Let $I_j$ contain the first-slot tests of epoch $j$, including
resident retries. Let $D_j$ be this set at the latest draw and
$S_j$ all labels tested since that draw through epoch $j$. Write
$L_j,F_j$ for the live and blocked counts in $S_j$. For any fixed
$\lambda>0$,
$$
 \lambda y-f \le
 \frac1E\sum_j\mathbb E\left[
 \lambda L_j-F_j-\frac{\lambda}{b}(|S_j|-|D_j|)\right]+o(1). \tag{1}
$$

Indeed each blocked label retries forever on the same stretch after
its first test. Replacing its failures by $b$ per epoch in $S_j$
overcounts by at most $bd$ per stretch for $d$ relays. The final
drain adds at most $d$ deliveries. Live attempts are bounded by
$bL_j$, less any skipped marked live tests. On a copy at $j+1$,
all of $S_j\setminus I_{j+1}$ are such omissions. Their expected
number is at least $(1-r)\mathbb E(|S_j|-|I_{j+1}|)$ counting zero
on redraws, since first choices precede the flag. Finally, for
$a_j=\mathbb E|I_j|$ and $z_j=\mathbb E|D_j|$ we have $z_1=a_1$ and
$z_j=(1-r)z_{j-1}+ra_j$. Thus $\sum_j(a_j-z_j)$ has magnitude at
most $d/r$. Shifting one index costs at most $d$. After normalization
these errors are $O(r+1/(Er))$.

Condition on the draw dates and history up to the first decision at
the latest draw. The forced tests in $D_j$ have mean score
$(\lambda-1)|D_j|/2$. Order later first tests sequentially, breaking
simultaneous ties arbitrarily. Their conditional expected increments
in (1) are
$$
 (1+\lambda)p-1-\lambda/b,
$$
where $p$ is the live posterior just before the test. Repeated tests
reveal no further information. The choice to probe depends only on
observed bits and independent randomness, so $p\le P$ even with
adaptive stopping. Taking $\lambda=1$ proves the cutoff.

## Both signs of pair correlation

For two fair bits let $\rho$ be their correlation and
$u=(1+|\rho|)/2$. Their joint law gives each equal outcome probability
$(1+\rho)/4$ and each unequal outcome $(1-\rho)/4$. Hence $P=u$.
For $u>(1+1/b)/2$ use the following rule on a matching covering both
labels. Other relays, if present, stay unused.

Start in mode one with one primary label. Test it in the first slot.
If it works for positive correlation, or fails for negative correlation,
test the other label in slot two as well. In mode two test both labels
in slot one. Throughout the rest of the epoch keep testing the chosen
labels. A full relay tests itself. Select the next mode from the
observed outcomes.

- After testing only one label, keep mode one with that label.
- After testing both with positive correlation, use mode one if
  both worked, choosing either primary, and mode two otherwise.
- After testing both with negative correlation, use mode one if
  exactly one worked, with the failed label primary. Otherwise use
  mode two.

No resident is omitted. On a copy, mode and tested set persist.
With two successes and positive correlation the primary works again,
so the second label is tested again. With a split and negative correlation
the failed primary again triggers the second test. Thus on a fresh draw
the probability of moving from one to two is $(1-u)/2$. The reverse
probability is $u/2$ for positive correlation and $u$ for negative.
The stationary mass $w$ of mode one is respectively $u$ and
$2u/(1+u)$. The two-state chain with copy probability $1-r$ gives
the same limiting frequencies because $Er\to\infty$.

Per draw, mode one adds a second test with probability $1/2$ and
conditional success probability $u$. Mode two adds none. Each added
label contributes its outcome on every copy, except that the first
slot skips one live test whenever the next mode uses one label and
both were tested. In stationarity the mean number skipped is $w/2$,
the mean number added, since incoming and outgoing mode sizes have
equal means. Redraw epochs have vanishing weight. Hence
$$
 y=1-\frac w2+\frac{wu}2-\frac{w}{2b},\qquad
 f=1-\frac{wu}2,\qquad y-f=\frac w2(2u-1-1/b)>0.
$$
This serves at least $1/2$. Together with (1) it proves the exact
two-label threshold and sharpness of the general posterior cutoff.
For larger graphs this pair test is sufficient for a saving.

## Three exits can beat every pair

On $K_{2,3}$ draw uniformly from the three singleton and three
two-element live sets. Each pair has correlation $-1/3$. After two
successes the third exit is blocked. After two failures it works,
and after a split it is fair. Test $A,B$ each first slot. When both
fail, use $C$ in all remaining slots. Otherwise keep using the live
members of $AB$. Failed residents always retry. The third label
never fails and is always vacant at a redraw. This gives
$$
 y=1+\frac{b-1}{6b},\qquad f=1.
$$
In particular the price is below three at both floors $1/2$ and $1$.

At $b=2$ this price is **optimal**. Take $\lambda=12/13$ in (1).
A later probe scores $6/13$ if live and $-19/13$ if blocked.
After two tests only two failures warrant the remaining probe,
worth $6/13$. After a single failure the best continuation starting
with a second test scores
$(2\cdot6-19+6)/39=-1/39$, since that test works with probability
$2/3$. After a single success the second test works with probability
$1/3$ and gives no profitable continuation. Starting from zero tests
the first optional probe therefore has negative value too. For
$|D_j|=0,1,2,3$ the best expected scores including the forced tests
are respectively $0,-1/26,0,-3/26$. This proves $f\ge12y/13-o(1)$.
No pair can beat three at this epoch length, since $1/3<1/2$.
The rule attains $38/13$ attempts per delivery for every positive
floor through $13/12$. The proof leaves longer epochs open for this law.

## Simultaneous success or failure on any graph

Suppose all exits share one fair bit. Let $m\ge1$ be the maximum
matching size and put $k=m(b-1)$. The exact minimum excess at any
rate $0\le y\le m/2$ is
$$
 f_{\min}(y)=\max\left\{\frac{by}{k+1},
                    by-\frac{k}{2}\right\}. \tag{2}
$$
The ratio $2+f_{\min}(y)/y$ is nondecreasing, so the same formula
evaluated at a positive floor gives its least price. At $m=2$ the
floor $1/2$ costs $2+b/(2b-1)$ and floor one costs exactly three.

For the lower bound call epoch $j$ active if a test has occurred
since the latest draw through epoch $j$. The first test time is
independent of the shared bit conditional on draw dates and past
history, since no outcome arrives before it. Let $a$ be half the
mean active fraction. Each bit value therefore accounts for $a$.
Write $i_+,i_-$ for the epoch averages of expected first-slot test
counts multiplied by the indicators of live and blocked respectively.
Let $\phi$ count expected failed exits per slot, so $\phi\le f$.
On blocked active epochs there is a retry every slot after activation,
giving $\phi\ge a-o(1)$. Also $i_-=\phi+o(1)$, since the set of
failed tests on a blocked stretch only grows. Each label can first
join after slot one in at most one epoch per stretch. On a blocked draw
all initial tests remain failed until the next draw. Fairness of the
bit given $D_j$ and the telescope above therefore give
$2\phi\ge i_++i_--o(1)$, hence $i_+\le f+o(1)$.
On live active epochs the last $b-1$ slots deliver at most $k$,
since all old residents clear in the first slot. Hence
$$
 by\le ka+i_++o(1)\le ka+f+o(1).
$$
Use $a\le1/2$ and $a\le f+o(1)$ to obtain (2). The live matching
bound gives capacity $m/2$ up to at most $d$ extra deliveries per
stretch and the terminal drain.

For attainment fix $h$ of the $m$ matching edges. Each first slot
test these $h$ only. If they work, use all $m$ for the remaining
slots. Otherwise let the $h$ residents retry alone. No other
resident can arise. The limiting point is
$((k+h)/(2b),h/2)$. Randomizing initially among silence, $h=1$
and $h=m$ traces both segments.

## Replay

From the routing directory run the [exact checks](../../scripts/experiments/spare_corr.py)
with `python3 scripts/experiments/spare_corr.py`. They enumerate fresh
masks and copy actions for both correlation signs, solve the
six-mask stopping problem and check the two segments of (2).

## Connected nodes

- Uses [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Uses [When does a first-slot wait save attempts?](../../anchors/spare.md)
- Enables [Why the best use of a spare relay changes at ten slots](../../causeways/spare.md)
- [Research index](../../INDEX.md)
