---
id: "proof-growing"
title: "How the crossing moves when reporting delays grow with the horizon"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-segments", "proof-equal", "sea-lanes", "proof-rare-general", "proof-visibility"]
enables: []
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/growing.py", "command": "python scripts/experiments/growing.py", "last_exit_code": 0}]}
extension_hooks: []
---

# How the crossing moves when reporting delays grow with the horizon

Keep the [three-relay model](segments.md) with A initially installed.
Sort the three labels as $i,j,k$ in order of their positive report ages
$a\le b\le d$. The ages and their order may depend on $E$. Define
$$
 \ell=2a+b
    +\frac38(b-a)\mathbf1_{A\ne i}
    +\frac{11}{32}(d-b)\mathbf1_{A=k}.
$$
The expression is independent of how ties are ordered. If
$\ell\to\infty$ and $d=o(E\ell)$, the unique optimal crossing satisfies
$$
 \boxed{E\ell(1-p_E)\longrightarrow \tfrac13.}
$$
In particular a common age $d_E\to\infty$ gives
$E d_E(1-p_E)\to1/9$ with **no restriction on how fast the common
age grows**. This includes $d_E\gg E$. It also distinguishes which
relay reports late. If A alone has age $d\to\infty$ and the others
have age one, then $E d(1-p_E)\to32/33$.

The proof uses the monitoring dates as well as traffic. For
$0\le c\le3/8$, $r=1-p=c/(E\ell)$ and $E\ge3$, put
$M=E+d-1$, $\eta=Mr$. Uniformly over all such ages,
$$
 \left|32(R_E-Q_E)+5-15c\right|\le820\eta .
$$
The numerical error bound favors a short proof over a small constant.
Under the stated assumptions $\eta\to0$. The scaled differences
therefore have opposite signs at any two nearby fixed arguments
straddling $1/3$, and [finite uniqueness](segments.md) gives the limit.

## One redraw, including a redraw during monitoring

Subtract the common baseline $B$ of three losses per all-dead traffic
epoch. Write $N$ for the number of redraw flags at dates
$-d+1,\ldots,E-1$. It has mean $\eta$. Let $z$ be the initial mask at
$-d$. A redraw samples a new independent mask $m$ from the same law
$\mu$, with weights $w$ of 1 on empty and full and 5 on every other
mask, divided by 32. It may repeat $z$.

Fix a private seed. On the path with no redraw and initial mask $z$,
denote the commands by $J_z(t)$. The centered expected loss on this
event, conditional on $N=0$ and averaged over $z$, is at least
$12/32$. Indeed, on a nonempty mask a failed A costs at least one,
and on a dead mask storage saves at most three. In addition, for
every $z$ with A live, departing from A anywhere in this command
sequence costs at least one on that mask.

Now condition on exactly one flag, at $s$. At epoch $t\ge\max(s,0)$
put $u=t-s$. Call a selection a miss if $m$ is nonempty and the
selected exit fails. A report reveals the new bit of label $h$ exactly
when $u$ is at least its age. If all revealed new bits match $z$,
the entire observed history agrees with the path giving $J_z(t)$.
This includes a redraw in monitoring. There is no report of the flag.

The following lower bounds are in units of $1/32$ of miss probability
over $m$, at fixed $z,s,t$. The last column is an additional lower
bound when A works in $z$ and $J_z$ stays on A for the entire run.

| Elapsed $u$ | New bits available | Always | Extra in that case |
|---|---|---:|---:|
| $0\le u<a$ | None | 15 | 0 |
| $a\le u<b$ | $i$ | 5 | $10\mathbf1_{A\ne i,\ i\in z}$ |
| $b\le u<d$ | $i,j$ | 0 | $5\mathbf1_{A=k,\ z\cap\{i,j\}\ne\varnothing}$ |
| $u\ge d$ | All | 0 | 0 |

With no new bit the selected label fails on three nonempty masks.
With just bit $i$, when it is bad, choosing either other lane misses
at least the mask with only its alternative live. When it is good,
an unchanged good bit forces the old choice. If that choice is A and
$A\ne i$, two masks have $i$ good and A bad. With two bits available,
if A is the remaining lane and some visible lane worked in $z$, the
mask obtained by deleting A from $z$ has weight 5 and leaves both
visible bits unchanged.

Each traffic epoch has **exactly one** possible flag date $s=t-u$
for each $0\le u<d$, even if $d>E$. Thus summing the always column
over flag dates and traffic gives $E[15a+5(b-a)]$. The extra column
gives $E U(z)$, where
$$
 U(z)=\mathbf1_{A\in z}\left(
 10(b-a)\mathbf1_{A\ne i,\ i\in z}
 +5(d-b)\mathbf1_{A=k,\ z\cap\{i,j\}\ne\varnothing}\right).
$$
The two groups of old masks have total weights 6 and 11 when their
label conditions hold. Consequently
$$
 3\big[15a+5(b-a)+\mathbb E_z U(z)\big]=15\ell .
$$

## Pricing a miss and a preemptive switch

On a single redraw, every miss after that date loses three offers
except for at most one admission per blocked lane across the new run.
A dead run has centered cost at least minus three by storage. Hence
the total centered loss is at least three times the number of misses
after that date minus six. More generally any path with $N\ge1$ has
centered cost at least $-3(N+1)\ge-6N$.

One could depart from A on the unchanged path to reduce the extra
column. The cost on the no-redraw event already pays for its entire
omission. Conditional on each old mask, compare the setup cost $p^M$
to the additional charge $p^{M-1}3ErU(z)/32$ for single flags. A
positive maximum of $U$ is attained on masks of total weight at least
6. For example, when $A=k$ both terms take their maximum together on
the two masks with A and $i$ live. Therefore
$$
 3Er U(z)/32 \le 3Er\mathbb E_z U(z)/6
 \le 15c/6 \le 15/16 < p ,
$$
since $E\ge3$, $\ell\ge3$ and $c\le3/8$. We may charge both columns
for all old masks after including the no-redraw contribution.
Averaging also over any private seed proves
$$
 R_E-\mathbb E B\ \ge\
 X-6\eta,\qquad X=\frac{12p^M+15c\,p^{M-1}}{32}.
$$

## A causal attaining rule to first order

Start from the complete report $z$ dated $-d$. Until any reported bit
differs from $z$, propose A if live in $z$, otherwise its first live
label in $i,j,k$ order, or $k$ if none is live. Once any difference
has appeared, always propose $i$ if its latest report is good, then
$j$ if its latest report is good, and otherwise $k$. Count all
received monitoring reports when detecting a difference. Use these
proposals except that when $z$ is dead the first three actual
commands visit all three lanes once. This fills the buffers on a
frozen dead mask.

On a path with no redraw this rule averages $12/32$ centered losses.
For a single flag the **proposals** attain both columns. With only
$i$ revealed bad they always choose one of the other two, incurring
weight 5. With $i$ revealed good they choose it unless a previously
working A is retained on unchanged reports. With two bits available
the only possible miss is an undetected failure of that retained A
while another lane still works. A complete new report eliminates
misses.

For $N\ge1$ the actual centered loss is at most three times all
proposal misses plus $14N$. Charge the first three epochs at most
nine and the first subsequent working selection at most one if it
occurs immediately after that prefix. Thereafter a working selection
costs zero unless the route or the mask changed since the preceding
epoch. Detection can change the proposal once, and updates of the two
fast reports can change it at most $2N$ further times. The traffic
mask changes at most $N$ times. These allowances sum to at most
$11+3N\le14N$. Dead epochs have nonpositive centered loss.

It remains to control several flags without charging an entire horizon
to a rare event. Put $b'=\max(b,\text{age of A})$. Every proposal
miss requires a redraw among the $b'$ boundaries entering epochs $t-b'+1,\ldots,t$. Otherwise the
two fastest labels and A are all up to date. Before detection these
bits match $z$, so the proposed lane works whenever any lane works.
After detection the fast pair alone suffices. On $N\ge2$ there must
also be another distinct flag anywhere in the $M$ boundaries. By
independence and a union bound, the expected number of proposal
misses on this event is at most $E b'(M-1)r^2$. Since
$b'/\ell\le32/11$, three times this quantity is at most
$3c(32/11)\eta<4\eta$. This proves
$$
 R_E-\mathbb E B\le X+18\eta .
$$

## The queue comparison

On no flags, the frozen queue optimum is $17/32$ above the baseline.
The recency rule attains this conditional value. On the remaining
paths, storage gives every rule a lower bound of $-6N$ and recency
costs at most $6N$ above the baseline. Indeed the
[constant-mask bound](../sea/lanes.md) charges at most three to each
nonempty run and the dead runs only save admissions. As
$1-p^M\le\eta$, this gives
$$
 |Q_E-\mathbb E B-17/32|\le7\eta .
$$
Combining the estimates and using
$|32X-12-15c|\le(12+15c)\eta$ proves the claimed bound.

## Finite checks

[The packet and information checks](../../scripts/experiments/growing.py)
cover all six label orders. They minimize over the available actions
after grouping masks by the visible prefix in each of 192 cases, both
with and without the constraint to retain A on unchanged reports.
They replay 20,736 arbitrary command words with a mask change and
check the proposed rule on 28,800 single-flag paths and 64,512
two-flag paths. The tests include $E=3$ with all ages 19. At ages
$(2,9,13)$ the three positions of A in increasing age order give
$\ell=13,125/8,17$ respectively. The limiting argument uses the
uniform inequalities above.

[The exhaustive checks](../../scripts/experiments/growing.py) replay the
single-flag miss bounds and the causal rule for all permutations of the
three labels at selected age vectors. They also test the multiple-flag
allowance on two-flag tapes. The estimates for arbitrary horizons and
flag counts are proved above.

## Connected nodes

- Uses [One crossing at every horizon of at least two epochs](segments.md)
- Uses [Four occupancy counts when all report ages agree](equal.md)
- Uses [When long holds favor queue observations on parallel relays](../sea/lanes.md)
- Uses [A limiting crossover for every fixed vector of positive report ages](rare-general.md)
- Uses [Which reports are enough to reverse the ranking?](visibility.md)
- [Research index](../../INDEX.md)
