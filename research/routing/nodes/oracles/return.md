---
id: "oracle-return"
title: "When a failed resident is worth more than a working relay"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["oracle-multi-return", "friction-multi-basis", "sea-return-probe", "friction-return-low"]
enables: ["friction-return-completion", "proof-return-rank", "oracle-return-audit", "causeway-return"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/return_oracle.py", "command": "python scripts/experiments/return_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# When a failed resident is worth more than a working relay

On the common-probability grid from the [four-label experiment](multi-return.md),
both signs survive four rounds on **every loopless matroid with five or
six labels**.
**Unequal probabilities reverse both signs on just three labels.**
The three-label example has a unique stationary bias, and every tight
hold there still works immediately after silence.

Use the [labelled program](../proofs/multi-graph.md) with hidden common
redraws, independent bits, automatic retries, optional idling and $b$
slots per epoch. A slot can use any independent subset of the marked
working labels $L$. Each failed label in $F$ retries. A hold earns
$\lambda$ times its mean copy sends per slot minus $|F|$. On a fresh
draw it reveals the whole first disagreeing batch, or all batches on
agreement. A probe tests one unmarked bit at zero reward and time.
Write $V_n$ for the value with $n$ holds remaining and $V_0=0$.

## An exact stationary reversal

Take three sources with distinct relays $A,B,C$, so every subset is
feasible. Let $s_A=9/10$, $s_B=s_C=1/10$, $b=10$ and $\lambda=3$.
At gain $g=13/5$ the bias normalized at empty marks satisfies
$$
 V(A,BC)=\frac{18636080794}{33907073085}
 > V(\varnothing,BC)=\frac{2814030878}{6781414617}
 > V(\varnothing,ABC)=\frac25.
$$
Here the failed $A$ usually signals a redraw before either risky relay
must be tried. At $(A,BC)$ a tight schedule waits on the retry alone,
sends to $B$ in slot two, then to both $B,C$ eight times. A fresh draw
forces the test of $B$ with probability $1/10$ and of $C$ with
probability $1/100$. When all three are marked working, the only
tight union is $A$.

The [exact checker](../../scripts/experiments/return_oracle.py)
supplies six rational numbers $w_{jk}$ for a failed $A$, where $j,k$
are respectively the failed and working counts among $B,C$. For a
working $A$ the entry is $w_{j0}+4$, and for an unmarked $A$ it is
the fresh weighted average of the failed and working entries. The
checker expands all 27 states, verifies every Bellman maximum and
classifies all ties.

* An unmarked $A$ must be probed.
* With $A$ working, every tight action holds with union $A$.
* With $A$ failed, every tight action holds with union $L$.

Thus all five strict reductions of the live set preserve the value.
Under any tight choices, successive all-live outcomes lead with
positive probability to $(\varnothing,A)$. Indeed the first such
draw clears all residents. Probe $A$ if needed, then the next all-live
draw leaves just $A$. To see uniqueness, subtract the displayed
solution from any other normalized tight solution. Both have the
optimal gain by the finite program. At a maximum of the difference,
a tight row for the other solution must also be tight here, and all
its positive-probability successors remain maximizers. At a minimum
use a tight row here. Both extrema therefore occur at
$(\varnothing,A)$, and normalization makes the difference zero.
Sending only to $A$ whenever vacant attains $3(9/10)-1/10=13/5$.

## Exhaustion at common probability

Use $s=1/4,1/2,2/3,9/10$, $q=1-s$, $b=2,3,10,18$, and
$\lambda\in(q/s)\{1,63/50,4\}$. At every round from one to four,
for every state $x=(F,L)$ and unmarked $i$, check both signs
$$
 V_n(F+i,L)\le V_n(x)\le V_n(F,L+i).
$$
For every tight hold with union $P\subsetneq L$, check
$V_n(F,P)=V_n(F,L)$ directly. Count each state and distinct such
union once per setting and round, including ties. The same schedule
has identical reward and fresh law at both states.

| Labels | Matroids | Matching menus | Settings | Sign pairs | Smaller tight unions |
|---:|---:|---:|---:|---:|---:|
| 5 | 21 | 21 | 1,008 | 1,632,960 | 393,638 |
| 6 | 60 | 58 | 2,880 | 16,796,160 | 4,061,171 |

The checks also test the finite [probe loss bound](../sea/return-probe.md).
For $s_i$ the success probability, $q_i=1-s_i$ and $P_i$ the conditional
probe mean, the one-round induction $m_n\le q_i(1+m_{n-1})$ gives
$$
 0\le V_n(x)-P_iV_n(x)\le q_i(1-q_i^n)/s_i .
$$
Of the 18,429,120 comparisons, 1,252,512 attain the upper bound.
As a control outside matroids, allow every subset of $ABCD$ or $E$
alone. Use success probabilities $(1/4,1/2,2/3,9/10,1/3)$, $b=3$ and
$\lambda=0$. All 1,620 comparisons attain the bound, since an extra
failure lasts until the first successful retry or the horizon.

## What was enumerated

Start with every singleton and the empty set. From a rank $k$
truncation, choose a family of $(k+1)$-sets whose every $k$-subset
is present. For each chosen set $B$ and each old basis $D$, require
some $i\in B\setminus D$ with $D+i$ chosen. This is exactly the new
augmentation condition. Smaller sets can augment against a $k$-subset
of $B$ by induction. Every loopless matroid occurs by its successive
truncations. Quotient by permutations at each rank.

Separately, add one source at a time with every possible neighborhood,
again identifying relabellings. The [maximum matching argument](multi-return.md)
bounds the number of sources needed by the number of labels. The two
six-label exceptions to matching representation are the rank-two
matroid excluding pairs $AB,CD,EF$, and the rank-three matroid excluding
triples $ABC,ADE,BDF,CEF$. All smaller sets in each are independent.

For a direct recursion let $p(x)$ be the fresh probability of the
marks and store $p(x)V_n(x)$ with denominators cleared. The probe
candidate is just the sum of the two weighted child values. For each
$F$ work forward one slot at a time, grouping prefixes by the union
sent on agreement. Add the copy reward and the weighted $V_{n-1}$
entries for every observation first disagreeing in that slot. Include
all retries in the simultaneous opener. Add the remaining agreement
entry at the end. Future increments depend only on the current union,
so retaining the best prefix for each union suffices. With common
probabilities, relabellings preserving the menu also preserve all
these values. The table counts each representative with its orbit size.

As a check on asymmetry, use fair bits, $b=10$ and $\lambda=63/50$.
The two-round loss from forcing $E$ first on $AB,CD,ACE$ is
[359/8000](../friction/multi-basis.md). On $DEF,BCF,ACE$ the value
at empty marks is $8781/8000$. **Every member of the basis $ABD$**
loses $1/8000$ if required as the first probe. Each of $C,E,F$
is tight. Finite tests of individual probes or returns leave the
general stationary return question open.

## When a return probe can fit in the hold

For an example with a strict need to recheck under a particular hold,
take $AB,C$ with independent success probabilities $(3/4,3/4,1/6)$,
$b=6$ and $\lambda=4$. The same checker verifies a stationary solution
with gain $703/208$. At $(\varnothing,ABC)$ the schedule $A$ once,
then $AC$ five times is tight. After silence it falls short by
$$
 V(\varnothing,AC)-V(\varnothing,ABC)=16481/68094.
$$
The only tight action at $(\varnothing,AC)$ probes $B$. On success
the same hold is tight again. Equivalently, send to $BC$ instead
of $AC$ in the final slot of the original hold. This schedule is
also tight and its union already includes every working mark.

In fact on any loopless matroid with $d$ labels and $b\ge d$, every
tight hold with a [return witness](../proofs/multi-graph.md) can be
replaced by a tight hold needing no recheck after silence. This uses
only the probe equalities and works even with dependent labels.

Write $P$ for the original union. Keep each slot with a new live test,
and always keep the opener if $F\ne\varnothing$. Move the other slots
to the end and fill them from a basis of $P$. An empty opener with
$F=\varnothing$ reveals nothing and can move too. Service cannot fall,
and the fresh observations are unchanged. At most
$|P|+\mathbf1_{F\ne\varnothing}$ slots were kept. Thus at least
$|L\setminus P|$ final slots remain.

For each successive witness label $i$, use one such slot to serve a
basis of $P\cup\{i\}$ containing $i$, possible by augmentation. On
agreement this tests only $i$ for the first time. A failure stops the
fresh transition. The expected continuation is unchanged by the tight
probe equalities, and copy service cannot fall. The original hold was
tight, so the new one is tight too. Its union is $P\cup W$ for the
witness set $W$. The original hold is tight at $(F,P\cup W)$ by the
witness assumption, giving $V(F,P\cup W)=V(F,L)$. This equality
transfers the new hold to its own silent successor.

## Connected nodes

- Uses [Does a silent redraw reveal too much to the optimizer?](multi-return.md)
- Uses [Every matchable first probe is tight](../friction/multi-basis.md)
- Uses [The loss from forcing a single probe](../sea/return-probe.md)
- Uses [Every tight solution can be monotone in the live marks](../friction/return-low.md)
- Enables [Every costless test set can be extended to a basis at no loss](../friction/return-completion.md)
- Enables [A return theorem through rank five for fair exits](../proofs/return-rank.md)
- Enables [Independent replay of the queue price and report-age results](return-audit.md)
- Enables [Can an unchanged queue hide a reason to switch relays?](../../causeways/return.md)
- [Research index](../../INDEX.md)
