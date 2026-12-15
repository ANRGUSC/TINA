---
id: "proof-return-rank"
title: "A return theorem through rank five for fair exits"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-16"
depends_on: ["proof-matching-queue", "proof-multi-graph", "proof-return-unequal", "proof-return-frontier", "sea-return-rank", "sea-return-probe", "oracle-return"]
enables: ["proof-return-delay", "proof-return-spares", "oracle-return-audit", "causeway-return", "proof-age-transfer"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/ReturnRank.lean", "theorems": ["Routing.ReturnRank.Fresh.batch", "Routing.ReturnRank.rank", "Routing.ReturnRank.gates", "Routing.ReturnRank.extra", "Routing.ReturnRank.Batch.onSuccess", "Routing.ReturnRank.Batch.later", "Routing.ReturnRank.Batch.mismatch", "Routing.ReturnRank.Batch.loss", "Routing.ReturnRank.Pair.both", "Routing.ReturnRank.Pair.opener", "Routing.ReturnRank.Pair.inner", "Routing.ReturnRank.Pair.outer", "Routing.ReturnRank.Pair.payment", "Routing.ReturnRank.Extension.hold", "Routing.ReturnRank.Extension.signs", "Routing.ReturnRank.Extension.finite", "Routing.ReturnRank.Extension.stationary", "Routing.ReturnRank.Extension.forget"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# A return theorem through rank five for fair exits

Use the [matching queues](matching-queue.md) with saturated sources, unit buffers, free rematching, optional waiting, mandatory retries and terminal recovery. Take the limit of $E$ epochs with redraw probability $r$ per boundary, $r\to0$ and $Er\to\infty$ at fixed graph and epoch length. Matching rank means the most relays that can receive simultaneously. There is no redraw announcement.

More generally let the usable labels form any finite loopless matroid of rank $M$.
A slot may send to any independent subset of the vacant labels.
On each common redraw the exit bits are independent with common
success probability $0<s<1$. Put $q=1-s$. Take $b\ge2$ slots per
epoch and any price weight $\lambda\ge0$.

**Every tight hold remains tight immediately after silence** if
$$
 M\le3 \qquad\text{or}\qquad s\ge\tfrac12\ \text{ and }\ q(M-3)\le1 .
$$
Thus the result covers ranks through three for any $s$, through
five for fair exits and through thirteen at $s=9/10$. There is no
restriction on the number of spare labels.

Use the [hidden labelled program](multi-graph.md) for the score
$\lambda y-f$ with optional idling and automatic retries. For every
normalized stationary Bellman solution with some row tight at every
state, and also at each finite horizon from zero,
$$
 V(F+i,L)\le V(F,L)\le V(F,L+i)
$$
for every unmarked $i$, where $+i$ adds the label to a set.
Here $F$ contains the failed residents and $L$
the marked working labels. Thus if a tight hold uses union $P\subseteq L$,
its identical reward and fresh law at $(F,P)$ give $V(F,P)\ge V(F,L)$.
The opposite inequality follows by adding working marks. The
[queue implementation](multi-graph.md) can keep the same schedule on
agreement without periodic rechecks. On matching graphs in this range
the labelled bound therefore gives the whole limiting price curve.

## What an additional fresh test can cost

Write $W$ for the current value and $V$ for the continuation after a
hold. Use $W=V$ in the stationary case, subtracting the common gain
from every hold reward. At a positive finite horizon use the previous
horizon for $V$. The [probe loss bound](../sea/return-probe.md) gives
$$
 0\le V(x)-P_jV(x)\le c,\qquad c=q/s,
$$
where $P_j$ averages over the two new marks of a free label $j$.
Consequently appending compulsory fresh tests costs between zero and
$c$ times their expected number. Apply the inequalities conditionally
before each test and sum. Inside a simultaneous batch one can order
the observations for this calculation, keeping the entire batch
compulsory. Omitting a test saves its cost in this comparison only
when the longer observation tree extends the shorter one.

Fix $i$ and compare the states $x^-=(F+i,L)$ and $x^+=(F,L+i)$.
Take any hold at $x^-$. Its first two send sets are $A,D$. Put
$a=|A|$, $h=|F|$ and $R=\operatorname{rank}(L+i)$. We construct a
hold at $x^+$ with at least as many sends **over the whole epoch**.
Having one fewer resident raises the copy reward by at least one.
It suffices to show that the mean fresh continuation drops by at
most one. All proposed sends are fixed on the copy path before any
fresh bits are exposed.

## A nonempty opener

Here $a\ge1$. First suppose $A+i$ is independent. Open with $A+i$, then repeat a
basis of $L+i$ containing it. Each slot sends at least as much as
before. The two fresh opening batches observe the same labels
$F\cup A\cup\{i\}$. If a bit in $F\cup A$ differs, both stop.
If $i$ fails, the new schedule stops and the old one may test more.
Only agreement on $F,A$ with a fresh success of $i$ can cost.
The new schedule then forces at most $R-a-1$ more tests. Its mean
loss is bounded by
$$
 q^h s^{a+1}c(R-a-1)\le s q(M-2)\le s(1+q)\le1 .
$$

Suppose next that $A+i$ is dependent. Choose $j\in A$ so that
$A'=(A\setminus\{j\})\cup\{i\}$ is independent of size $a$.
Such a choice exists by extending the independent singleton $i$ in
$A+i$. Keep $A$ on opening. In slot two use $A'\cup S$, a basis of
$A'\cup D$ extending $A'$. We may take $S\subseteq D\setminus A$,
since $j$ is spanned by $A'$. This slot sends at least $|D|$.
Starting in slot three, if present, repeat a basis of $L+i$ extending
$A'\cup S$.

On a mismatch in $F,A$, the new opening omits the old test of $i$.
On agreement, it tests $i$ in slot two simultaneously with $S$.
If $i$ fails, the new schedule stops there. The old one had to test
all of $S$ in its second slot, so cannot have higher conditional mean.
If $i$ succeeds, the old schedule stops on opening. The new one forces
at most $R-a$ additional labels including $S$. Thus the mean loss is
at most
$$
 q^h s^{a+1}c(R-a)\le s^a q(M-a).
$$
For $M\le5$ this is at most $4sq\le1$. For $a\ge2$ it is at most
$s^2q(M-2)\le s^2(1+q)\le1$. The old schedule may have arbitrary
overlapping send sets throughout.

## A singleton opener parallel to the new working label

The remaining nonempty case has $M\ge6$, $A=\{u\}$ and $u,i$
parallel. Thus $q\le1/3$ and $s\ge2/3$. Put $p=q^h s$, the
probability of agreement on $F,A$. If $R=1$ the preceding loss is
zero. Otherwise consider two cases.

**If $|D|\le1$**, open with $A$, then send $i,j$ in slot two for any
independent pair containing $i$ inside $L+i$. Complete to a basis
from slot three. Each slot covers the old sends. On a mismatch in
$F,A$, omitting $i$ helps. On agreement, order the new second batch
with $i$ first. Compared with stopping after $F,A,i$ the old mean
can only fall. The new schedule forces $j$, then at most $R-2$ more
tests only if $i,j$ both succeed. The mean loss is bounded by
$$
 p c[1+s^2(R-2)]\le q+s^2(1+q)=1-sq^2 .
$$

**If $|D|\ge2$**, choose $j\in D$ independent with $u$ by augmentation.
It is also independent with $i$. Open with $u,j$. In slot two extend
$i,j$ to a basis of $D+i$ using members of $D$, and from slot three
complete to a basis of $L+i$. Each slot again covers the old sends.

On a mismatch in $F,A$, compare both openers with the common
observation of $F,A$. The new opener adds $j$ at cost at most $c$,
while the old one adds $i$ at nonnegative cost. On agreement in
$F,A$, if $j$ fails the new hold stops without seeing $i$. For the
comparison only, append a compulsory test of $i$ on this branch,
which can only lower the new mean. We can now condition on $i$.

* If $i$ fails, the old schedule has to test all of $D$. The augmented
  new one stops after observing a subset of those tests.
* If $i$ succeeds, the old schedule stops on opening. Beyond the
  common tests the new one forces $j$, and only on its success
  can it force up to $R-2$ more tests.

Given agreement on $F,A$ the mean loss is at most
$s c[1+s(R-2)]\le1+sq$. Including the mismatch branch gives at most
$$
 (1-p)c+p(1+sq)\le q^2/s+s+qs^2
 =1-q^2(1+s-1/s)\le1 .
$$
Here $p\le s$, $c\le1$ and $s\ge2/3$. The appended test was used
only in the mean comparison. The schedule makes no decision within
a simultaneous batch.

## An empty opener

Let $A=\varnothing$. When $R=1$ repeat $i$ throughout. Both observe
$F,i$ on opening, and only the old schedule might test more. Assume
$R\ge2$ from now on.

For $M\le3$ open with $i$, use an independent pair $i,j$ in slot
two, then complete to a basis from slot three. The first two slots
send three in total, covering $|D|$. Later slots send $R$. Only
agreement on $F$ and success of $i$ can cost. The new schedule then
forces $j$ and only on success can it force a further $R-2$ tests.
The loss is bounded by $q^h s c[1+s(R-2)]\le q(1+s)\le1$.

For $M\ge4$ put $N=\max(5,M)$, $k=N-3$ and $t=\min(R,N-2)$.
Then $k\ge2$, $kq\le1$, $c\le1$ and $2\le t\le R$.
Use the following nested sets, truncated at $b$ slots and repeating
the final basis if necessary.

* If $|D|\ge2$, choose $j\in D$ independent with $i$. Open with
  $i,j$, extend to size $t$ in slot two and to size $R$ in slot
  three. The first two slots send $2+t\ge R\ge|D|$.
* If $|D|\le1$, open with $i$, then send an independent pair $i,j$,
  extend to size $t$ in slot three and to size $R$ in slot four.
  The first two slots send three, and the first three send
  $3+t\ge1+R$. These cover the old totals for each possible horizon.

In both cases later slots send $R$. On a mismatch in $F$ the first
construction forces just one extra opening test $j$ at cost at most
$c\le1$. The second forces none. Condition now on all of $F$ failing
again. If $i$ fails, the new schedule stops at opening. In the first
construction the old schedule must then test every member of $D$,
including $j$. In the second the new one has no extra test. If $i$
succeeds, the old schedule stops at opening. The new one forces $j$
and, only on success, up to $t-2$ further labels followed on agreement
by up to $R-t$ more. The loss given agreement on $F$ is at most
$$
 s c\{1+s[t-2+s^{t-2}(R-t)]\}
 \le q\{1+s[k-1+2s^{k-1}]\}.
$$
Indeed either $t=R$ or $t-2=k-1$ and $R-t\le2$. To see that the
right side is at most one it suffices to bound
$q[k-1+2(1-q)^{k-1}]\le1$. Put $m=k-1$ and $x=mq$. Then $x\le s$ and Bernoulli's inequality gives $s^m\le s/(s+x)$ by expanding $(1+q/s)^m$. Hence
$$
 1-q(m+2s^m)\ge 1-x-\frac{2qs}{s+x}
 =\frac{(s-x)(x+s-q)}{s+x}\ge0.
$$
Averaging over agreement and mismatch finishes the comparison.

## From holds to the two inequalities

Induct on the number of free labels other than $i$. First show
$W(x^-)\le W(x^+)$. If a hold is tight at $x^-$, the comparison above
proves it. If a probe of $j\ne i$ is tight there, take the same probe
at $x^+$ and compare its two children by induction. Independence
gives identical branch probabilities. The probe inequality at
$x=(F,L)$ now gives $W(x)\ge qW(x^-)+sW(x^+)\ge W(x^-)$.

For $W(x)\le W(x^+)$, a tight hold at $x$ can ignore the extra working
mark. A tight probe of $i$ gives the inequality by the comparison just
proved. Any other tight probe again uses the induction hypothesis at
both children. When no other free label remains the latter cases
requiring $j$ are absent. This proves both signs, including ties and
zero price. The zero-horizon case holds by definition.

## Earlier sends when the slope is high

For fair exits and any integer $k\ge2$, the same two signs and
immediate return hold whenever
$$
         \lambda\ge b(1-1/k), \qquad M\le 1+k+k2^k.
$$
Thus $k=2$ covers rank eleven at $\lambda\ge b/2$, and $k=3$
covers rank 28 at $\lambda\ge2b/3$. In particular at $b=2$ the
labelled program is exact at **every slope through rank eleven**.
Indeed for $0\le\lambda\le1$ the dual $g=0$,
$V(F,L)=\lambda |L|-|F|$ is feasible. Each test has nonpositive
mean increment and a hold earns at most $V(F,L)$ on a copy.
Idling from empty attains zero. Only the upper slopes need the
comparison of tight actions.

More generally let $c=q/s$. The same comparison of
$x^-$ and $x^+$ works if some integer $k\ge1$ satisfies
$$
        ck\le1+k\lambda/b,\qquad
        s^{k+1}(M-1-k)\le q k,\qquad cq\le\lambda/b.
$$
The third condition can be dropped at $b=2$.

Keep the notation $A,D,F,R$ above. Let $A'$ be a basis of
$A\cup\{i\}$ containing $i$. For the opener retain $O=A\cup\{i\}$
if independent, otherwise $O=A$. Thus $O$ and $A'$ have the same
closure and the same size. Choose $S\subseteq D\setminus A$ such
that $A'\cup S$ is a basis of $A'\cup D$. Write $m=|S|$.

Put $j=\min(k,R-|A'|)$. If $m\ge j$, choose $J\subseteq S$ of
size $j$. Otherwise extend $S$ to $J$ of size $j$ inside $L\cup\{i\}$,
keeping $A'\cup J$ independent. For $b=2$ instead take
$j=\min(k,m)$ and $J\subseteq S$. Open with $O\cup J$, use
$A'\cup S\cup J$ second and complete to a basis of $L\cup\{i\}$
from slot three. Both first sets are independent by the closure
equality. The copy score rises by at least
$$
 1+\frac{\lambda}{b}(j+e),\qquad e=(j-m)_+,
$$
since the opener gains at least $j$ sends and the second slot gains
at least $e$.

Condition on the common observations of $F,A$. Their probability
of agreement is $p=q^{|F|}s^{|A|}$. On disagreement the extra cost of
$J$ is at most $cj$. Here either both openers test $i$ or its
omission helps the new one. On agreement append a test of $i$ for the
comparison if the new schedule would stop without it. This can only
lower the new mean. Now condition on $i$.

* On failure the old schedule must test all of $D$. The new one
  stops by the second slot after at most $e$ additional labels
  outside those old tests. When $J\subseteq S$, append the rest of
  $D$ to the new branch as needed, at no benefit in mean. When
  $S\subseteq J$, expose $S$ first. The new branch adds $e$
  extra tests, while the old one finishes $D$ and may continue.
  In both cases the cost is at most $ce$.
* On success the old schedule stops at opening. The new one tests
  $J$ and only if they all work can it add further labels. Their
  number is at most $n=R-|A'|-j$, or $n=m-j$ when $b=2$.

The loss is therefore at most
$$
 c\{j+p[s^{j+1}n-qj+qe]\}\le cj+cqe .
$$
Indeed $n=0$ when $j<k$ and otherwise $n\le M-1-k$. Since
$j\le k$, the first condition gives $cj\le1+j\lambda/b$. Either
$e=0$ or the last condition pays the remaining charge. This proves
the required comparison. All movements of a test within its batch
or additions to a stopped branch are for bounding the mean alone.

To cover **all floors** take $\lambda=c$ in the three conditions. They then hold for every higher slope. The [idle certificate](return-spares.md) covers every lower slope. With $b=2$ choose $k=\lfloor2/c\rfloor$ whenever this is positive. With $b>2$ and $bq\le1$ use $k=\lfloor b/(c(b-1))\rfloor$. In both cases the resulting rank range is
$$
 M\le 1+k+\left\lfloor\frac{qk}{s^{k+1}}\right\rfloor.
$$
For $s=9/10$, this gives $M\le32$ at two slots, $M\le19$ at three slots and $M\le14$ at ten slots. The two-slot bound combined with [the spare count](return-spares.md) covers **all graphs with at most 42 usable relays** at that reliability. With fair bits the corresponding two-slot guarantee is thirteen relays. These improved bounds use the written comparison above. They do not assume monotone values for tight solutions below break-even.

## Price and formal scope

Take the ratio of expected transmissions to expected deliveries. At a positive delivery floor $\rho$ up to the expected live rank the limiting minimum is
$$
 2+\frac1{\rho}\sup_{\lambda\ge0}\{\lambda\rho-g(\lambda)\}.
$$
Here $g$ is the optimum of the finite labelled program. The [queue implementation and floor proof](return-unequal.md) apply verbatim once monotonicity is obtained. In particular the supply of possible histories has disappeared from the optimization. The number of states can still grow as $3^d$ in the number $d$ of relays.

[ReturnRank.lean](../../lean/Sea/ReturnRank.lean) checks the [paired-tree payment and induction](../sea/return-rank.md), including scaled inequalities for the simpler condition $q(M-2)\le1$. The schedules above, the artificial test and both stronger rank estimates are written arguments. The [asymmetric calculator](return-frontier.md) tests its chosen holds individually even where this theorem applies.

## Connected nodes

- Uses [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Uses [An exact certificate for hidden changes on a matching graph](multi-graph.md)
- Uses [An exact price criterion with unequal exit probabilities](return-unequal.md)
- Uses [When a fifth relay first lowers the price on an asymmetric graph](return-frontier.md)
- Uses [Paying for additional tests with a saved retry](../sea/return-rank.md)
- Uses [The loss from forcing a single probe](../sea/return-probe.md)
- Uses [When a failed resident is worth more than a working relay](../oracles/return.md)
- Enables [Adding a relay can more than double the delay needed for a joint win](return-delay.md)
- Enables [Exact hidden prices with few extra relays](return-spares.md)
- Enables [Independent replay of the queue price and report-age results](../oracles/return-audit.md)
- Enables [Can an unchanged queue hide a reason to switch relays?](../../causeways/return.md)
- Enables [How much does a wrong live probability cost?](age-transfer.md)
- [Research index](../../INDEX.md)
