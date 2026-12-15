---
id: "hybrid-spare-silent"
title: "A hidden redraw can force the last test"
state: "S6"
track: "hybrid"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-spare-count", "friction-spare"]
enables: ["sea-spare-allocation", "proof-spare-frontier", "proof-spare-side", "proof-spare-biased", "proof-spare-hidden"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Hybrid/SpareSilent.lean", "theorems": ["Routing.SpareSilent.Rule.shadow", "Routing.SpareSilent.Rule.coupled", "Routing.SpareSilent.Rule.dichotomy", "Routing.SpareSilent.drift", "Routing.SpareSilent.telescope", "Routing.SpareSilent.stagger", "Routing.SpareSilent.finite"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/spare_silent.py", "command": "python scripts/experiments/spare_silent.py", "last_exit_code": 0}]}
extension_hooks: ["H67"]
---

# A hidden redraw can force the last test

Suppose $m$ sources can cover any $m$ of $d=m+1$ relays. Route
changes are free. Use the [matching queues](../proofs/matching-queue.md)
with independent live probability $0<s<1$ on each fresh mask. A redraw
is **never announced**. The sender can use the whole queue history,
private randomness and arbitrary partial or empty matchings.

With $m$ failed residents and a single known working vacancy, a
sender that serves the vacancy even once during a copy epoch also
tries it on a fresh all-failed draw. Until that first use both
histories look identical. The price of avoiding this test is an
entire copy epoch without service. The same argument works with
fewer residents, provided we remember the order of the first tests.

## A finite bound for every failure count

Take $E$ epochs of $b\ge2$ slots, redraw probability $0<r<1$ after
the initial draw, $p=1-r$ and $q=1-s$. Mark every label tested since
the latest draw, clearing all marks just before a fresh opener.
Count a resident retry as a test. At a uniform slot, **before**
service, let $n$ be the number of marks and $k$ the number marked
failed. Define
$$
 L_i=\Pr(n=d,k=i),\qquad D=L_d,
 \qquad C_i=\binom mi,\qquad g_i=q^i s^{m-i}.
$$
For $1\le i\le m$, let $e_i$ be the expected number **per epoch**
of marked live omissions after the opening slot at states $n=d,k=i$.
Each missed label counts once per slot. These charges are disjoint
and exclude the unavoidable omission with $d$ marked live exits.

In order of first test since the draw, break simultaneous ties by
fixed label order and append any untested labels in that order. Let
$t_i$ be the probability that $n=d$ conditional on exactly $i$
failures among the first $m$ labels of this list. Then
$$
 \boxed{p(L_i+C_iD)\ \le\ C_i t_i+\frac{e_i}{b-1}
                  +\frac{p}{Er g_i}+\frac{p C_i}{E}.} \tag{1}
$$
The left side can lose its factor $p$ at cost at most $C_i r$ on
the right. In particular with $g=q^d$ and $i=m$ this gives
$$
 \frac Dg\ \ge\ L_m+D-\frac{e_m}{b-1}
                    -r-\frac1E-\frac{1}{Er q^m}.
$$

To justify the conditional probabilities, fix the sample time, draw
dates, seed and history preceding the latest draw. Reveal bits only
upon first test. An untested bit cannot change any earlier action or
observation. The next bit therefore has its original law, even for
adaptive choices. The list completed at the sample time has iid bits,
and whether the final test has occurred is determined before its
outcome is exposed. Call the event $n=d$ with $i$ failures in the
first $m$ a **record** for $i$. Its probability is $C_i g_i t_i$.
The probability that it occurs and the last bit fails is
$q C_i g_i t_i$. In particular $D=q^d t_m$.

## The two possible copy paths

Index epochs by $j=0,\ldots,E-1$. Let $a_j,\ell_j,d_j$ be the
probabilities after $j$ complete epochs of a record for $i$, of
$n=d,k=i$, and of $k=d$, respectively. Set them to zero initially.
Write $x_j=\ell_j+C_i d_j$.

Fix the history to this boundary, the old mask and the private tape.
The opening tests are chosen before the new innovation. Write $w_j$
for the probability that the opener tests all labels, $u_j$ for its
intersection with $n=d,k=i$ at the preceding boundary. Since every
resident retries, $w_j\ge d_j+u_j$. On a redraw these complete
openers give record probability $C_i g_i$ each.

Now start in $n=d,k=i$ with an incomplete opener. Follow the actions
the sender would take on a copy for all $b$ slots.

* If some label is never tested, it is marked live. It contributes
  $b-1$ post-opener omissions. Write $c_j$ for the unconditional
  probability of these starting histories and tapes, before choosing
  between copy and redraw.
* Otherwise let $z$ be the last distinct label tested on that path.
  It is live on the copy since every failed resident tried in the
  opener. A fresh mask matching the old mask off $z$ has probability
  $g_i$. On this event all choices and outcomes agree until the
  batch containing $z$. That batch is already chosen. Its full test
  set agrees too, even if $z$ now fails. This forces a record by
  the end of the epoch.

Let $F_j$ be the probability of a record by epoch end conditional on
a redraw. The disjoint contributions give
$$
 F_j\ge g_i(C_i w_j+\ell_j-u_j-c_j)\ge g_i(x_j-c_j).
$$
This uses no information about the policy on other histories. A
record persists on every copy. Consequently
$$
 a_{j+1}\ge p a_j+r g_i(x_j-c_j). \tag{2}
$$
For $j=0$ take $c_0=0$. The initial draw satisfies (2) directly.

## From epoch boundaries to all slots

Let $v_j$ and $y_j$ be the slot averages within epoch $j$ of the
record probability and the weighted state probability defining $x$,
respectively. Let $h_j$ count the expected omissions defining $e_i$
in that epoch. Then
$$
 v_j\ge p a_j,\qquad y_j\le x_{j+1},
 \qquad h_j\ge p(b-1)c_j.
$$
The first comparison keeps only copies. The second holds because
once all labels have been tested, the failed count stays fixed to
epoch end. The third uses the first copy case.

Sum (2) and use $a_0=0$. This gives
$\sum_j x_j\le \sum_j(a_j/g_i+c_j)+a_E/(r g_i)$.
Since $\sum_j y_j\le \sum_j x_j+x_E$, multiplying by $p/E$ gives
$$
 p(L_i+C_iD)\le C_i t_i+\frac{e_i}{b-1}
                 +\frac{p a_E}{Er g_i}+\frac{p x_E}E .
$$
Use $a_E\le1$ and $x_E\le C_i$ for (1). Keeping the stronger
bound on $F_j$ gives a version with $C_iD$ replaced on the left
by $C_i w-w_i$, where $w,w_i$ are the epoch averages of $w_j,u_j$.
Only $\ell_j$ then needs to shift by one epoch, so $\ell_E$ replaces
$x_E$ on the right. All errors vanish at fixed $s,m,b$ as $r\to0$
and $Er\to\infty$.

## Checks

[SpareSilent.lean](../../lean/Hybrid/SpareSilent.lean) permits an
arbitrary history type and an update using the chosen tests and the
tested live set. Theorems `Rule.shadow`, `Rule.coupled` and
`Rule.dichotomy` prove agreement of the histories, preservation of
first-test dates, and the two copy cases. Theorems `drift`,
`telescope`, `stagger` and `finite` prove the weighted arithmetic
through the exact endpoint terms with $r=Q/(P+Q)$, $g_i=U/V$ and
common integer scaling. The conditional laws, interpretation of
these counts and the real-parameter argument are given above.

The [finite replay](../../scripts/experiments/spare_silent.py)
checks every copy sequence of vacant-label subsets with at least one
entering resident for $m=1,2,3$ and $b=2,3$. Of 3,138 paths, 1,040
skip a live label throughout, 528 test everyone at the opener and
1,570 force later completion on matching outcomes. The 31,656 fresh
replays for paths reaching all labels include both outcomes of the
last label and stop new admissions at the first visible difference.

## Connected nodes

- Uses [What a relay test costs when only one label can be spared](../proofs/spare-count.md)
- Uses [What does a redraw announcement buy after the first slot?](../friction/spare.md)
- Enables [Repairing the rows and allocating the last tests](../sea/spare-allocation.md)
- Enables [Exact delivery and transmission cost on a circuit with one spare relay](../proofs/spare-frontier.md)
- Enables [What a fixed relay tells the competing sources](../proofs/spare-side.md)
- Enables [Exact price on every bipartite graph with one spare relay](../proofs/spare-biased.md)
- Enables [Ten slots without a redraw announcement](../proofs/spare-hidden.md)
- [Research index](../../INDEX.md)
