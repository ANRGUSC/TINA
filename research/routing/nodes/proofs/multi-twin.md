---
id: "proof-multi-twin"
title: "The value of a third automatic retry on a shared clock"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-multi-drift", "anchor-multi", "proof-spare-side", "proof-matching-queue"]
enables: ["proof-multi-four", "oracle-multi-return", "proof-multi-alarm", "causeway-multi", "oracle-multi-audit"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/MultiTwin.lean", "theorems": ["Routing.MultiTwin.capacity", "Routing.MultiTwin.advance", "Routing.MultiTwin.length", "Routing.MultiTwin.initial", "Routing.MultiTwin.bounded", "Routing.MultiTwin.probe", "Routing.MultiTwin.mixed", "Routing.MultiTwin.allRows", "Routing.MultiTwin.tight", "Routing.MultiTwin.counts", "Routing.MultiTwin.copy_bound", "Routing.MultiTwin.exceptional", "Routing.MultiTwin.finite", "Routing.MultiTwin.strict"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/multi_twin.py", "command": "python scripts/experiments/multi_twin.py", "last_exit_code": 0}]}
extension_hooks: []
---

# The value of a third automatic retry on a shared clock

Take two disjoint copies of $K_{2,3}$ in the [matching queue](matching-queue.md)
with free changes. Each epoch has ten slots. All six exits are independent
fair bits on each common draw. Write $y,t$ for expected deliveries and
attempts per slot across both groups, including recovery, and $f=t-2y$.
At $\lambda=63/50$, as $r\to0$ and $Er\to\infty$, the optimal limiting
score with one controller is

$$
\boxed{G=\sup(\lambda y-f)=\frac{222785631931}{425264384000}
      =\frac{4191}{8000}+\frac{252763}{425264384000}.}
$$

The strict improvement over comparing two tests comes from a group
whose **three residents all retry**. A change in the third outcome
occasionally lets the other group leave its spare alone. No extra
transmission is needed to get that observation.

| Information and rule | $y$ | $f$ | $\lambda y-f$ |
|---|---:|---:|---:|
| Independent clocks, optimal | $475/192$ | $83/32$ | $67/128$ |
| Shared clock, compare two tests per group | $10439/4320$ | $121/48$ | $4191/8000$ |
| Shared clock, optimal | $20551811737/8505287680$ | $2143957015/850528768$ | $222785631931/425264384000$ |
| Common flag after the opener, optimal | $12/5$ | $5/2$ | $131/250$ |

## Which tests to compare

Remember a pair or all three labels in each group. Start with any
pair. All residents retry in every slot.

1. Open with the remembered pair. When remembering three labels,
   omit one previously working label from the opener if possible.
   Thus the opener tests two labels unless all three have residents.
2. After a two-test opener try the omitted label in slot two if exactly
   one test failed. There is one further reason to try it. If the group
   entered with three remembered labels and two residents, try it
   whenever **both groups' opening queues are unchanged**. Check
   each tested label, including a possible third resident. If both
   groups qualify, both try the omitted label in slot two.
3. Serve the tested working labels up to the two-source limit through
   the rest of the epoch, including in slot two alongside any extra test.
   Remember the tested set, retaining just a pair if all three worked.

The spare fits in slot two because its use requires at least one
failure on the two-test opener. With a redraw flag, allow the extra
unchanged-queue rule only on copies. For the two-comparison baseline,
ignore the third test on a full opener, fixing which two to compare
before seeing outcomes. For just one group, check only its own queues.

## The joint transition on a draw

Write $nk$ for the two counts in one group, $n$ labels tested since
the latest draw and $k$ of them failed. These true counts are for
analysis. A failure remains resident. The settled states are
$20,22,30,31,32,33$. In state $30$ only a pair is remembered, with
the same behavior as $20$. Every copy preserves the true state.
On a copy the group's admissions and failures per slot are

$$
 a(nk)=\min(2,n-k)-\tfrac1{10}\mathbf1_{nk\in\{31,32\}},
 \qquad k.
$$

In $31$ the usual one-failure rule restores the working label.
In $32$ both opening tests fail on a copy, and the unchanged-queue
rule restores the sole working label. In $33$ all three retry.

Use state names as unit masses. Without the unchanged-queue rule the
fresh law is $p=(20+22+31+32)/4$ after a two-test opener, and
$q=(30+3\cdot31+3\cdot32+33)/8$ after a three-test opener.
For a settled pair $s$ let $B_s$ be the product of these two laws,
using $q$ exactly on coordinates $33$. Let $h$ count those coordinates.
A fresh draw reproduces every opening observation with probability
$2^{-4-h}$. Conditional on this event the individual laws are

| Old state | $u$ without the extra rule | $v$ with it |
|---|---|---|
| $20,30$ | $20$ | $20$ |
| $22$ | $22$ | $22$ |
| $31$ | $(31+32)/2$ | $(31+32)/2$ |
| $32$ | $22$ | $(32+33)/2$ |
| $33$ | $33$ | $33$ |

The actual fresh row is
$$
 P_s=B_s+2^{-4-h}(v_1\otimes v_2-u_1\otimes u_2).
$$
In particular, from $(32,32)$ replace the common match by **two**
independent final probes. From $(32,33)$ the match has probability
$1/32$ instead of $1/16$. For the two-comparison baseline use $1/16$
throughout and take $u=v=(32+33)/2$ on $33$ in the conditional table.
These changes account for all silent redraws, even ones followed by
further identical observations.

Write $Q(s)=\sum_i[\lambda a(s_i)-k_i]$, using the same expression
also on incomplete states. Solve
$$
 G+V(s)=Q(s)+P_sV,\qquad (p\otimes p)V=0.
$$
For the optimum the following table gives $26579024000\,C(s)$,
where $C(s)=-P_sV$ and thus $V(s)=Q(s)-G-C(s)$. Substitute the
table in the preceding rows to verify all equations.

| | $20,22,30$ | $31$ | $32$ | $33$ |
|---|---:|---:|---:|---:|
| $20,22,30$ | 0 | 0 | 6640596 | 3767447692 |
| $31$ | 0 | 0 | 6585300 | 3767447692 |
| $32$ | 6640596 | 6585300 | 13172301 | 3770713531 |
| $33$ | 3767447692 | 3767447692 | 3770713531 | 7534784765 |

After startup the transition is $(1-r)I+rP$. The mean change of
$V/r$ given $s$ is $G-Q(s)$. Sum over epochs. Replacing copy rewards
by actual rewards on the initial and fresh epochs costs $O(1/E+r)$,
and the boundary error is $O(1/(Er))$. Solving the same equations
separately for admissions and failures gives the displayed rates.
Every admission delivers, with one final exit for each remaining
resident. Attempts equal twice admissions plus failures and rejections.
The rule makes no rejections.

## A converse using the first two slots

Condition on the seed, history and flags **through the preceding
epoch**. The current flag stays hidden. An unmarked exit still has
its independent fair law, since changing that bit would preserve the
entire observed history. Extend $V$ to all 100 pairs of counts by
testing in each group until at least two labels are marked, then
testing the third if the count is $21$. Take the mean of the settled
values. These separate tests commute, and $V(00,00)=0$.

For a new test let the loss be the current $V$ minus its average after
the test. The loss is zero at $00,10,11,21$. At $20$ it is at least
$0.56$, and at $22$ at least $0.0039$. Indeed, holding the other
coordinate fixed, subtract the mean for $30,31$ or $32,33$ respectively
from the displayed potential. Incomplete other coordinates average
these same inequalities. Thus any further adaptive tests, including
a simultaneous batch exposed in fixed order, cannot raise expected $V$.

First consider an epoch whose hypothetical copy never probes an
unmarked label. Its copy path is deterministic. Let $R$ be its copy
score per slot and $W$ an upper bound on the expected end potential
on a fresh draw. We prove $R+W\le G+V(s)$.

* For $h$ groups at $33$ put $C_h=-B_sV$, determined entirely by $h$.
  The values scaled by the table denominator are $0,3767447692,7534784765$.
  The table gives $0\le C(s)-C_h<1/2000$ at every settled pair.
  At an incomplete pair, completing the tests in the extension of
  $V$ leaves $h$ unchanged. Each step with $n<2$ raises mean $Q$ by
  $0.13$ and a step from $21$ raises it by $0.004$. Hence
  $G+V(s)\ge Q(s)-C_h-1/2000$, with at least $0.004$ more for an
  incomplete pair.
* A fresh opener with only the compulsory $h$ full groups has mean
  potential $-C_h$ just after opening. Testing fewer than two labels
  elsewhere leaves this mean unchanged, by zero loss through the
  second test. Each **additional** full opener costs at least
  $0.56/4=0.14$ in this mean. Its first two fresh bits both work with
  probability $1/4$ and all other losses are nonnegative. This charge
  remains valid conditioning on the other group's bits.
* Each extra full opener can raise $R$ above $Q(s)$ by at most
  $\lambda/10=0.126$. Every other group can at most attain its own
  term of $Q$. Thus any extra full opener, or any incomplete state,
  already gives the inequality. With neither present, missing even
  one admission from the copy maximum costs $0.126$, also sufficient.
  This covers policies that delay a test to learn the other spare's
  outcome.
* It remains to consider a settled pair serving at its copy maximum
  with just the mandatory full openers. Each other opener now tests
  two labels. In groups $31,32$ the omitted working label must return
  in slot two. On an exact match the fresh branch must make those
  same choices. Elsewhere allow arbitrary probes at zero elapsed
  time, bounding the continuation by the one-test inequalities.
  In particular a probe at $21$ is free in expected potential. The
  resulting bound is exactly $W=P_sV$. The extra probes at $32$ on
  a joint match are precisely the correction in the transition table.
  Thus $R+W\le Q(s)+P_sV=G+V(s)$.

To include all remaining epochs, let $Z$ denote the actual score per
slot in an epoch and $V'$ its end potential. If the hypothetical copy
would probe an unmarked bit, its first such decision is certain before
that bit is exposed. Use $W=0$ in this case. In every case
$$
 \mathbb E[(V'-V)/r\mid\text{past}]\le W-V.
$$
On a copy with no new mark, $Z+W-V\le G$. On any exceptional epoch
(a draw or a copy adding a mark), $Z+W-V\le G+13$ since $W\le0$,
$|V|<7$ and $Z\le4\lambda$. Rejected offers can only decrease the
score. There are at most seven exceptional epochs per draw including
the draw itself, as only six marks can be added before the next draw.
Sum from epoch two and bound the initial score separately, charging
it to the initial draw. This proves the finite upper bound
$$
 \lambda y-f\le G+91(r+1/E)+14/(Er).
$$
The argument covers idling, history dependence and private randomization.

## Comparisons and exact replay

With separate independent clocks, each group can simulate the other
group's entire randomness privately, maintaining the joint controller
and feeding it the real local outcomes. Its marginal score is therefore
bounded by the [isolated optimum](spare-side.md). With flags after the
opener the two fresh bit streams conditional on the common clock are
independent. The same simulation using the reported flags gives twice
the announced optimum. Independent application of the corresponding
one-group rules attains both sums.

Run [multi_twin.py](../../scripts/experiments/multi_twin.py) with
Python 3. It checks 10,816 labelled fresh-mask and following-copy
pairs per joint rule, including all compatible remembered labels and
the startup pair. It counts actually attempted hops, mandatory retries
and the drain. Independently it checks 120 single-probe inequalities
and 1,089 profiles for the first two slots per joint rule. With $j$
marked live labels, $x$ opening admissions and $z$ additional distinct
labels in slot two on a copy, admissions are bounded by
$x+\min(2,x+z)+8\min(2,j)$. The fresh bound uses the mean immediately
after opening, subtracting the potential lost on those $z$ new tests
weighted by the joint match probability. The flag version drops this
subtraction. The two-comparison potential fails the unrestricted
check by $1/8000$ exactly at $(32,33)$ and its swap. The optimal
potential passes every check.

## Formal check of every two-slot choice

[MultiTwin.lean](../../lean/Causeway/MultiTwin.lean) instantiates
[MultiDrift.lean](../../lean/Sea/MultiDrift.lean) at this support.
The state of each group is one of $00,10,11,20,21,22,30,31,32,33$.
Each new test records the group and the outcome expected on a copy.
Repeated entries of the same kind represent distinct labels.
The first batch contains every resident and the $x$ selected working
labels in each group. The second contains the $z$ further labels.
The plan finishes the first batch even if its first test differs,
then forces the second batch exactly on a joint match. After these
two slots allow arbitrary probes on the fresh branch.

Theorem `probe` checks every single test. Theorem `allRows` checks
the copy reward bound plus the exact fresh mean for all 1,089 legal
profiles. `tight` verifies equality at every settled pair for the
proposed rule, including $(32,32)$ and $(32,33)$. Its additional
one-failure triggers off the matching path preserve the mean by
`mixed`. The checks use kernel reduction and integer arithmetic.
The denominator $425264384000$ clears the potential entries, and
a further factor $64$ clears all means on up to six fair bits.

For redraw weight $Q>0$ and copy weight $P$, write $r=Q/(P+Q)$
and $C=20+G$. After division by the positive mass, horizon and
common scale, `finite` gives
$$
 \lambda y-f\le G+7Cr+14/(Er)+6C/E.
$$
This version uses the general bound of six on exceptional scores
and seven on the absolute potential. The earlier direct argument
uses the sharper fact $W\le0$. The formal input is a finite branching
history with the copy admissions bounded as above. The queue
interpretation, implementation from labelled memory and limiting
argument are supplied by the mathematical proof and packet replay.

## Connected nodes

- Uses [A finite upper bound from the first slot that reveals a redraw](../sea/multi-drift.md)
- Uses [What can one group learn from another group's retries?](../../anchors/multi.md)
- Uses [What a fixed relay tells the competing sources](spare-side.md)
- Uses [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Enables [When to try the fourth relay](multi-four.md)
- Enables [Does a silent redraw reveal too much to the optimizer?](../oracles/multi-return.md)
- Enables [How much can a whole graph gain from being told that interference changed?](multi-alarm.md)
- Enables [Can a retry on one route save attempts on a different route?](../../causeways/multi.md)
- Enables [Independent replay of the shared and mixed observations](../oracles/multi-audit.md)
- [Research index](../../INDEX.md)
