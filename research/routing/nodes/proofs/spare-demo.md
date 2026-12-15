---
id: "proof-spare-demo"
title: "Two sources at five quarters, with the flag after slot one"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-spare-drift", "anchor-spare", "proof-matching-queue"]
enables: ["proof-spare-frontier", "proof-spare-hidden", "causeway-spare"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/SparePrice.lean", "theorems": ["Routing.SparePrice.bounded", "Routing.SparePrice.probe", "Routing.SparePrice.batch", "Routing.SparePrice.fresh", "Routing.SparePrice.short_rows", "Routing.SparePrice.ten_rows", "Routing.SparePrice.up_to_nine", "Routing.SparePrice.floor_short", "Routing.SparePrice.at_ten", "Routing.SparePrice.floor_ten"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Two sources at five quarters, with the flag after slot one

For two sources and three independent fair exits, assume every pair
of labels can be matched. This covers both the complete graph and
the overlapping neighborhoods $AB,BC$. Let $y,t$ be expected
deliveries and attempts per slot in the limit $r\to0$, $Er\to\infty$
of the [queue model](matching-queue.md). At a total delivery floor of
$5/4$, the least limiting ratio $t/y$ is

| Slots per epoch | Information after the opening slot | Least ratio |
|---|---|---:|
| $2\le b\le9$ | Queues alone, or queues with a redraw flag | $107/35$ |
| $b=10$ | Queues with a redraw flag | $1083/355$ |

The second row gives a lower bound for the queue-only problem.
Neither row permits the first choice to use the current flag.

## All openings through nine slots

Use the [finite price certificate](../sea/spare-drift.md). Write
$k,\ell$ for the counts of failed and live marks, $u=\min(2,\ell)$
and $a$ for the number of admissions to old live labels. At a settled
opening $0\le a\le u$ and $k+a$ labels are tested, counting every
resident retry. On a fresh draw the mean potential after testing
$j$ labels is $W_j$.

Choose $F=7$, $L=9$, $H=-2b$ and $V(k,\ell)=8b(k-u)$. A new fair
bit preserves the mean potential except at $(0,2)$, where the
increase is $4b$. Thus $W_0=W_1=W_2=0$ and $W_3=b$. The opening
inequality reduces to

$$
 b(k+u-2-\mathbf1_{k+a=3})\le9(u-a).
$$

Since $k+a\le3$, the bracket is at most $u-a$. This proves the
inequality simultaneously for every $a$ through $b=9$. At
$(k,\ell,a)=(1,2,1)$ both sides equal nine when $b=9$.

The finite bound has $M=24b$, $C=98b$. Dividing by $bE$ gives

$$
 7t\ge23y-2-392r-\frac{48}{Er}-\frac{294}{E}
$$

for the finite means as well. In the limit this implies
$t/y\ge107/35$ when $y\ge5/4$. The [fixed pair and full search](../../anchors/spare.md)
attain the line at $y=1$ and $11/8$ using only queue observations.
Choose full search with probability $2/3$ for the stated floor.
Interpolating proves the whole line on that interval.

## A different certificate at ten slots

Take $F=142$, $L=180$, $H=-385$. The following entries are in epoch
units. Blank states would require more than three labels.

| $k$ | $\ell=0$ | $\ell=1$ | $\ell=2$ | $\ell=3$ |
|---:|---:|---:|---:|---:|
| 0 | 0 | $-1610$ | $-3215$ | $-3215$ |
| 1 | 1610 | $-5$ | $-1615$ | |
| 2 | 3225 | 1605 | | |
| 3 | 4845 | | | |

The mean increase for a new test is zero except at $(0,2)$, where it
is $800$. This gives $W_0=W_1=W_2=0$ and $W_3=200$. For each row
and allowed $a$, the slack

$$
 1420k-180(a+9u)+W_{k+a}+385-V(k,\ell)
$$

is nonnegative. Its minimum over $a$ in the ten states, reading the
table by rows, is $385,195,0,0,\ 195,10,0,\ 0,0,\ 0$. With
$M=4845$ and $C=19735$, the finite certificate implies

$$
 142t\ge464y-\frac{385}{10}
$$

in the limit. At $y\ge5/4$ this gives $t/y\ge1083/355$.

## How the announced flag attains the second line

Keep the actual label identities. Begin by testing a pair. At every
subsequent opening test two labels including all residents, unless
there are three residents, in which case all three retry. Fill the
remaining places with previously tested live labels. On an announced
copy, serve $u$ known live labels in each of the nine later slots.
On an announced redraw, discard the old marks and use the opening
outcomes. If a third test is needed, make it in slot two. The two
rules differ only on a pair of failures.

* **Rule A** makes the third test only after one failure and one
  success. The four settled states $(0,2),(1,2),(2,1),(2,0)$ each
  have probability $1/4$ following every fresh draw. From these
  states each opener tests exactly two labels. Mean service in the
  opener is $3/4$ and in the other slots $5/4$. Thus
  $(y,t-2y)=(6/5,5/4)$.
* **Rule B** makes the third test after either one or two failures.
  From a two-label opener the next failed counts $0,1,2,3$ have
  weights $(2,2,3,1)/8$. From a three-label opener they have weights
  $(1,3,3,1)/8$. Only count three entails a three-label opener, so
  its stationary probability is $1/8$. Mixing the rows gives
  $(15,17,24,8)/64$. The four counts earn $20,19,9,0$ admissions
  per copy epoch. Hence $(y,t-2y)=(839/640,89/64)$.

Copies preserve these counts. After at most two redraws the marginal
law agrees with the stated stationary law. The initial contribution
is $O(1/(Er))$, and the redraw epochs themselves have fraction
$O(r+1/E)$. Both points lie on the ten-slot supporting line. Use
Rule B with probability $32/71$ and Rule A otherwise to reach $5/4$.

The announcement can change the prescribed action. Starting Rule A
at $(2,1)$, both retries fail on a copy. The sender then serves the
known vacancy. Identical failures on a redraw instead make it stop
without trying that vacancy. A sender observing only the queues
cannot implement both continuations at this history.

## Formal check

[SparePrice.lean](../../lean/Causeway/SparePrice.lean) instantiates
the weighted history theorem with counts of old admissions, new
admissions and rejections in every slot. The old plus new admissions
and rejections together may be any legal total through two. The
fresh list contains all residents plus all admissions. The copy
list contains exactly the new admissions. Tests have identical
conditional laws, so the proof can use count states while the
history tree still retains every past choice and observation.

Theorems `probe`, `batch` and `fresh` check the one-bit and
multi-test means. Theorems `short_rows` and `ten_rows` check all
settled actions. Theorems `up_to_nine`, `floor_short`, `at_ten` and
`floor_ten` give the finite inequalities for arbitrary horizon and
integer branch weights. Identifying the weighted score with the
delivery and attempt ledger, taking limits and implementing the
two attaining rules are the arguments above.

## Connected nodes

- Uses [A finite price certificate for hidden redraws](../sea/spare-drift.md)
- Uses [When does a first-slot wait save attempts?](../../anchors/spare.md)
- Uses [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Enables [Exact delivery and transmission cost on a circuit with one spare relay](spare-frontier.md)
- Enables [Ten slots without a redraw announcement](spare-hidden.md)
- Enables [Why the best use of a spare relay changes at ten slots](../../causeways/spare.md)
- [Research index](../../INDEX.md)
