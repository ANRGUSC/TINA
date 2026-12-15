---
id: "proof-spare-count"
title: "What a relay test costs when only one label can be spared"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-spare", "proof-matching-queue", "proof-spare-circuits"]
enables: ["oracle-spare", "hybrid-spare-silent", "sea-spare-allocation", "proof-spare-frontier", "proof-spare-side", "causeway-spare"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/SpareCount.lean", "theorems": ["Routing.SpareCount.slot", "Routing.SpareCount.epoch", "Routing.SpareCount.epochs", "Routing.SpareCount.telescope", "Routing.SpareCount.opener", "Routing.SpareCount.collect", "Routing.SpareCount.short", "Routing.SpareCount.long", "Routing.SpareCount.line", "Routing.SpareCount.longFirst", "Routing.SpareCount.hidden", "Routing.SpareCount.longLast", "Routing.SpareCount.ledger", "Routing.SpareCount.capacity", "Routing.SpareCount.dual", "Routing.SpareCount.support", "Routing.SpareCount.floor", "Routing.SpareCount.denominator", "Routing.SpareCount.longDenominator", "Routing.SpareCount.shortFloor", "Routing.SpareCount.longFloor", "Routing.SpareCount.fairFloor", "Routing.SpareCount.slack", "Routing.SpareCount.threshold", "Routing.SpareCount.fairTen"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["H66"]
---

# What a relay test costs when only one label can be spared

Take the [matching queues](matching-queue.md) with free changes, aggregate service and independent, equally reliable exits. Focus on a circuit of $d=m+1$ labels, any $m$ matchable. Independent auxiliary labels on the same redraw clock may be available. All decisions in the opening slot precede information about that epoch's redraw. Allow even announcements of the flag **after** the opener in this note. There are $E$ epochs of $b\ge2$ slots each, $H=bE$. The first mask is fresh. Each subsequent epoch copies the last mask or, with probability $r$, draws a fresh mask. Every fresh bit works with probability $s$, independently, and $q=1-s$.

The sender sees occupancies and recalls its actions. A **test** means the relay tries the exit, including automatic retries. A rejection at a full queue adds one attempt, reveals nothing and can be simulated internally. Let $y,\phi,B$ be mean deliveries, failed exits and missed tests of marked live labels per slot on the circuit. The cost per slot is $2y+\phi$ plus rejections. As usual, a final resident drains once and counts toward deliveries. Expected totals are divided by the deterministic horizon throughout.

## Exposing bits in test order

At a uniform slot, mark every distinct circuit label tested since the most recent draw, through the end of this slot. Let $n$ be the number marked and $k$ the number marked failed. A label with a failed mark must hold a packet. All residents have failed marks since they automatically retry at every opening. A marked live label is empty after service. A mark can be unknown to the sender.

Condition on flags, the private seed, the past before the latest draw and auxiliary masks. Expose distinct first tests in order, breaking simultaneous ties before seeing their results. Append the remaining labels in a fixed order without testing them. Before each exposure the next label and the decision whether to test it by the chosen slot are determined by previous exposures. Its bit has fresh law. The resulting $d$ bits are independent with the same success probability $s$. Summing the contributions of actual exposures gives $\mathbb E k=q\mathbb E n$. The number of failed attempts in this slot is exactly $k$. Successful attempts are the number of marked live labels less the omissions. Thus, for $x=\mathbb E n-m$ and $R$ expected final occupancy,
$$
 y=s(m+x)-B+R/H,\qquad \phi=q(m+x),\qquad 0\le R\le d.
$$
The first equality allows $x<0$. Paying the basic price $2+q/s$ requires $B\to0$ at positive limiting rate without rejections.

Write $C_i=\binom mi$, $p_i=C_i q^i s^{m-i}$, $u=p_0$, $h=s^d$, $g=q^d$. At a uniform epoch end let $t_i$ be the probability all $d$ labels have been marked given exactly $i$ failed bits in the extended prefix of length $m$. Whether the last label is marked is independent of its bit. Put $L_i=\Pr(n=d,k=i)$ there. Then
$$
 L=\sum_{i=0}^d L_i=\sum_{i=0}^m p_i t_i,\quad
 A=L_0=h t_0,\quad D=L_d=g t_m,\quad
 L_i=q p_{i-1} t_{i-1}+s p_i t_i\quad(1\le i\le m).
$$
The same definitions and identities hold conditional on any current auxiliary vector of positive probability. The prefix is iid even though the sender may choose the order using side observations.

## Two charges for one omission

Fix $m,b,s$ and take $r\to0$, $Er\to\infty$. Work on a convergent subsequence of the bounded means. Within each stretch between draws, $n$ increases at most $d$ times. Full marking and each particular full outcome, once attained, persist. Thus changing from average slot to epoch end, or to the end of the opener, costs $O(r+1/E)$ for these counts since the expected number of stretches is $1+(E-1)r$. In particular $x\le L$.

Let $w$ be the fraction in expectation of openers **testing** all $d$ labels. Let $e$ be the mean per epoch of omissions on slots $2,\ldots,b$ beyond one per slot in the fully marked all-live state. These additional omissions are nonnegative since no live resident can remain after the opener. Then in the limit
$$
 \boxed{B\ge A,\qquad bB\ge L+(b-1)A-w+e,\qquad D\le w\le t_i\quad(0\le i\le m).}
$$

* In the fully marked all-live state, at least one live label goes untested except possibly on the very first slot of a fresh draw. If all labels are marked on opening, every untested one must be live. This gives the first two inequalities.
* If all were marked failed at the preceding epoch end, all retry. For the other direction a full opener is chosen before the flag. On a redraw it contributes mass $p_i$ to prefix class $i$ conditional on that choice. Once present, full marking with that prefix persists on every copy. Formally its probability $z_j$ at the end of epoch $j$ satisfies $z_j\ge(1-r)z_{j-1}+r p_i w_j$ with $w_j$ that epoch's full-opener probability. Sum over $j\ge2$ and divide by $Erp_i$. The endpoint error vanishes. The same argument conditional on an auxiliary vector works by multiplying the new term and divisor by its fresh probability, leaving both $D$ and $w$ unconditional. Thus $D\le w\le t_i(z)$ for every current vector $z$.

Writing $K=(b-1)h-1$ now gives $bB\ge x+K t_0+e$. If $K\le0$, use $t_0\le B/h$ to get $B\ge h x/(1+h)$. If $K>0$, it pays to bound $t_0$ **from below**. Which later tests the sender must repeat without an announcement is the missing constraint. In either case the capacity bound is $ds-h$. Indeed on the all-live event, probability $h$, either one marked live label is missed up to the opener exception or at least one label is unmarked. Conditional on incomplete marking, the next unmarked bit still has probability $s$ of working, so $h-A\le s(1-L)$. Combine with $x\le L$.

## Finite count certificate

[SpareCount.lean](../../lean/Sea/SpareCount.lean) uses integer counts
after clearing the denominators of the finite expectations. Write
$S/(S+Q)=s$, $U/V=h=s^{m+1}$ and $k=b-1$. The formulas below suppress
the common scale. In the file $H$ counts slots, $M=mH$, $X$ sums
the numbers of marks after service and $X-M$ can have either sign.
$L,A,B$ are slot totals. $W$ is $b$ times the number of full openers,
and $e$ is $b$ times the total excess omissions after the openers,
above the unavoidable all-live charge. Dividing these last two
quantities by $H$ gives means per epoch.

Theorem `slot` uses the retry identity and the at-most-$m$ tests on
an all-live slot after the first slot of a draw. In `epoch`, write
$L_0,L_1$ for the full-mark indicators after the first and last slots.
Full marks persist through the epoch. Moving the first-slot charge to
the slot total costs $k(L_1-L_0)$. Theorem `epochs` pays for each
decrease across a boundary with a draw, and for the last $L_1$ with
the initial draw. Theorems `telescope` and `opener` sum the recurrence
for the latest draw's full opener. With $D=1+(E-1)r$ expected draws
and $\delta=b(1-r)/r$, `collect` yields
$$
 X\le M+L,\quad A\le B+D,\quad
 kA+L+e\le bB+W+kD,\quad UW\le VA+U\delta.
$$
For $kU\le V$, `short` gives
$U(X-M+e)\le(U+V)B+VD+U\delta$.
For $K=kU-V\ge0$ and $Ut=VA$, `long` gives
$V(X-M)+Kt+Ve\le VbB+V(kD+\delta)$.

Theorem `line` accepts a separate constraint
$Z(X-M)\le a+ct+de+\eta$ with $Kd\le Vc$. It proves
$$
 (Vc+KZ)(X-M)\le VbcB+K(a+\eta)+Vc(kD+\delta).
$$
Theorems `longFirst` and `longLast` give the outer lines. The latter
uses `hidden`, which sums the live marginal of one chosen unmarked
label whenever marks are incomplete. All-live outcomes require that
label to work, hence $hH-A\le s(H-L)$. Together with the ledger this
also gives `capacity`, $Y\le (s(m+1)-h)H+R+D$.

Theorem `ledger` sums the conditional marginals of unmarked labels.
Theorems `dual`, `support` and `floor` convert any bound
$\alpha(X-M)\le\beta B+\epsilon$ into a price for $Y\ge G$.
With $\Delta=S\beta-(S+Q)\alpha$ the result before division is
$$
 (2\Delta+Q\beta)YG\le
 \Delta TG+Q(\alpha M+\beta R+\epsilon)Y.
$$
Theorems `denominator` and `longDenominator` check positivity,
the latter for $c/Z\ge h/s$. Theorems `shortFloor` and `longFloor`
combine the steps. Theorem `fairFloor` gives
$107Y+35J\le35T+5(9R+8D+\delta)$ through nine slots at floor $5/4$.

For exact limiting counts with no rejections, no recovery term,
$X=M+L$, $Ut=VA$ and $bB+t=kA+L$, `slack` prices the saving against
the short chord as $Q(kU-V)(B-A)/(SV-QU)$. Theorem `threshold` gives
the strict comparison for $B>A$, and `fairTen` checks the $1/224$
saving. The model supplies the retry and persistence facts, the
conditional laws and the opener recurrence. The count certificate
does not assume stationarity. Policy realization, additional
constraints for intermediate lines and limiting arguments are
separate from this file.

## Connected nodes

- Uses [When does a first-slot wait save attempts?](../../anchors/spare.md)
- Uses [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Uses [One spare on a graph](spare-circuits.md)
- Enables [A hidden redraw changes the first corner of the one-spare boundary](../oracles/spare.md)
- Enables [A hidden redraw can force the last test](../hybrid/spare-silent.md)
- Enables [Repairing the rows and allocating the last tests](../sea/spare-allocation.md)
- Enables [Exact delivery and transmission cost on a circuit with one spare relay](spare-frontier.md)
- Enables [What a fixed relay tells the competing sources](spare-side.md)
- Enables [Why the best use of a spare relay changes at ten slots](../../causeways/spare.md)
- [Research index](../../INDEX.md)
