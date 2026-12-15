---
id: "proof-return-frontier"
title: "When a fifth relay first lowers the price on an asymmetric graph"
state: "S7"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-16"
depends_on: ["anchor-return", "proof-multi-graph", "proof-multi-complete", "proof-multi-limit", "proof-multi-uniform", "friction-multi-basis"]
enables: ["proof-return-flag", "proof-return-delay", "proof-return-rank", "oracle-return-audit", "causeway-return", "proof-age-transfer"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/return_frontier.py", "command": "python scripts/experiments/return_frontier.py", "last_exit_code": 0}]}
extension_hooks: []
---

# When a fifth relay first lowers the price on an asymmetric graph

Take source neighborhoods $AB,CD,ACE$ and independent fair exits.
**The first saving from $E$ at a shared delivery floor comes at 18 slots.** At ten slots $E$ already
raises capacity from $31/16$ to $71/32$. Every floor through $31/16$
still costs exactly the same on the two graphs. At eighteen slots
adding $E$ saves attempts exactly for shared floors above $8719/4608$
deliveries per slot.

The [calculator](../../scripts/experiments/return_frontier.py) takes
arbitrary small bipartite graphs. It checks each result using rational
arithmetic, including the [return after silence](multi-graph.md).
It makes no general assumption about the ordering of the values of
different marked states.

Use the [matching queues](matching-queue.md) with free changes, optional
waiting, automatic retries, saturated offers and terminal recovery.
Each fresh mask has independent bits of common live probability $s$.
A single hidden clock redraws the mask with probability $r$ per epoch,
otherwise copying it. For fixed $b\ge2$ slots take $r\to0$ and $Er\to\infty$
over $E$ epochs. A floor allows vanishing shortfall. Write $y$ for
deliveries and $f$ for failed exits per slot in expectation. The price
at $y>0$ is $2+f/y$ attempts per delivery.

## Calculate and verify a policy

Run from the routing directory with Python 3.10 or later. Each source
has one neighborhood mask, with bits $1,2,4,8,16$ for $A,B,C,D,E$.

```sh
python scripts/experiments/return_frontier.py --graph 3 6 --slots 10 --live 1/2 --floor 5/4
python scripts/experiments/return_frontier.py --graph 3 12 21 --slots 18 --floor 31/16 > policy.json
python scripts/experiments/return_frontier.py --verify policy.json
```

The first graph is $AB,BC$. All pairs are matchable, so its price
agrees with the [complete calculator](multi-complete.md) on $K_{2,3}$.
For the requested floor use vertices 2 and 3, counting from zero.
Their delivery rates are $475/384$ and $839/640$. Select vertex 3
once at startup with probability $25/142$. The supporting line
$f\ge (90/71)y-77/284$ gives $f=373/284$ at the floor, hence price
$1083/355$.

* Omit `--floor` to compute the whole boundary alone. `--live`
  defaults to $1/2$. Above capacity the result is `infeasible`.
  At zero the price field is `null`. Use `--summary` to omit the
  certificates and policy tables.
* Each edge supplies `slope`, `gain` and `bias` for the bound
  $f\ge\lambda y-g$. Each positive vertex supplies an exposing
  slope, its own certificate, a policy and balanced row frequencies.
  `answer` interpolates the two specified vertices with the single
  startup coin `right_probability`.
* The table `probe_or_hold` follows `state_order`, pairs of failed
  and live masks $(F,L)$. An integer probes that one unmarked bit.
  A list gives successive send masks on a copy, repeating the last
  to the end of the epoch. Thus `[0]` idles. The `assignments`
  dictionary realizes each send by a tuple of single bits in source
  order, with zero for a waiting source.
* `--verify` accepts the full JSON and checks the boundary and its
  witnesses without invoking policy improvement. The search has
  $3^d$ states on $d$ usable labels. Larger graphs, long epochs and
  large denominators can be expensive. Failure of a return check
  stops the calculation and would leave attainability unresolved.

For the second command, the following code runs a slot at redraw
probability $1/1000$. Retain the same `sender` for all future slots.
Each call takes only the observed occupied mask before the new offers.

```python
import json
from random import SystemRandom
from scripts.experiments.return_frontier import Sender

with open("policy.json") as source:
    report = json.load(source)
sender = Sender.at_floor(report, "1/1000", SystemRandom())
first_slot = sender.send(0)
```

## Why the first strict saving occurs at eighteen

Deleting $E$ leaves masks $3,12,5$. Their matchable subsets are exactly
the proper subsets of $ABCD$. The [full-search endpoint](multi-uniform.md)
for this menu is $(31/16,479/240)$ at every epoch length. A fixed
matching gives $(3/2,3/2)$. For the larger graph at $b=17$ the exact
dual at $\lambda=17/15$ gives $g=1/5$. This bound carries down to
every shorter epoch. Append repeats of the busiest slot to any shorter
hold. They reveal no new labels on agreement, so its fresh transition
stays the same and its copy rate can only increase. The probe rows
stay unchanged. Also $f\ge y$ for fair exits, witnessed by
$V(F,L)=|L|-|F|$ at slope one and gain zero. The two lines meet at
the fixed point and the second passes through the deletion endpoint.
Thus interpolation settles the entire common domain for $2\le b\le17$.

At ten slots the next slope on the larger graph is $12349/8889$.
The [first-probe example](../friction/multi-basis.md) uses
$17/15<63/50<12349/8889$. The unique maximizing rates on **both**
graphs are $(31/16,479/240)$, giving support $1069/2400$. The
positive bias penalty for testing $E$ first can coexist with exactly
equal prices on the entire common domain.

At eighteen slots the first five vertices, including silence, agree.
The last common point is $(8719/4608,497/256)$. Between its delivery
rate and $31/16$, the two boundaries have respective slopes
$$
 \lambda_{\rm delete}=\frac65,\qquad
 \lambda_{\rm keep}=\frac{1243739985531858}{1088420821167431}.
$$
The next vertex with $E$ is above $31/16$. At the deletion capacity
the reduction in failed exits per slot is exactly
$$
 \left(\frac{31}{16}-\frac{8719}{4608}\right)
 \left(\frac65-\lambda_{\rm keep}\right)
 =\frac{1357738017982643}{522441994160366880}.
$$
This strict saving persists at that floor for every longer epoch.
Run the eighteen-slot policy on the first eighteen slots. In settled
epochs without disagreement repeat the busiest slot for the rest.
Otherwise wait through the added slots. Every remaining resident
already failed in slot eighteen, so the extra retries leave the
queues unchanged. The settled delivery rate weakly increases with
the same failed rate. Exceptional epochs have vanishing frequency.

## A return that discards an old success

At $b=18$ and $\lambda=63/50$ on the larger graph, the exposed point
and its gain are
$$
 (y,f)=\left(\frac{31021009}{14392368},\frac{18004763}{7995760}\right),
 \qquad g=\frac{37099433}{79957600}.
$$
One row of positive occupation $901/2398728$ has $F=E$ and $L=ABCD$.
Send $BD$ on opening, so $B,D,E$ are observed **together**, then
send $BCD$ on slots 2 through 18 if the observations agree. Its copy
reward is $(63/50)(53/18)-1=271/100$. Seven opening mismatches have
probability $1/8$ each. Agreement leads to the test of $C$, leaving
$(E,BCD)$ or $(CE,BD)$ with unconditional probability $1/16$ each.

With the empty bias normalized to zero, both $(E,ABCD)$ and $(E,BCD)$
select `[10,14]` and have bias $535994149/239872800$. The fresh mean
is $-69071/5996820$. Adding this mean to $271/100$ gives exactly
the common bias plus $g$. A silent change can erase $A$ without
changing the next decision. To inspect that row directly run

```python
from fractions import Fraction
from scripts.experiments.return_frontier import Graph

graph = Graph((3, 12, 21), 18)
opt = graph.support(Fraction(63, 50))
for state in [(16, 15), (16, 14)]:
    i = graph.idx[state]
    print(opt.actions[i], opt.value[i], opt.weights[i])
```

## Finding the supports with several recurrent classes

A policy may commit to different labels forever from different
initial states. The algorithm allows several closed classes. Let
$P$ be the policy transition matrix, $T$ diagonal with entries one
for holds and zero for probes, and $R$ the copy reward vector with
zero entries on probes. Discount each hold by $1-\epsilon$. There
are at most $d$ successive probes. Thus the discounted total solves
$J=R+(I-\epsilon T)PJ$ and is bounded by $\max |R|/\epsilon$.
It is rational in $\epsilon$ by finite elimination, so write
$J=G/\epsilon+V+O(\epsilon)$. Equating terms gives
$$
 PG=G,\qquad (I-P)V=R-TG.
$$
On each closed class, $G$ is constant. Normalize invariant weights
$\mu$ to unit hold mass. The coefficient at order $\epsilon$ gives
$\mu T P V=0$, fixing a separate offset per class. Solve these
equations there and then on transient states, whose restricted
$I-P$ is invertible. With a single class any common offset suffices.
The code solves for deliveries and failures separately.

At each state strictly improve the ordered pair
$(P_aG,\ R_a+P_aV-T_aP_aG)$ lexicographically, retaining the
incumbent on ties. Every changed row has strictly positive discounted
residual for sufficiently small $\epsilon$. Unchanged rows have zero
residual. The new discounted inverse is a convergent sum of nonnegative
matrix powers starting with the identity, hence values weakly increase
and strictly increase somewhere. Finitely many policies permit one
sufficiently small $\epsilon$ for all strict comparisons. No policy
can recur. At termination $G\ge P_a G$ on every row, so states of
minimum gain are closed under every action. Two idle holds can reach
empty marks with positive probability and probes from empty can reach
any state. Thus $G$ is a single scalar $g$ and all Bellman inequalities
hold.

The search keeps optimal prefixes by their union of sends. A slot
after opening that reveals nothing new can move to the end and use a
largest matching of the final union. Copy service can only improve.
The opening slot stays in place, including an empty opener. For
fixed $F$, any hold using union $U$ is available at every $L\supseteq U$
with exactly the same evaluation. On final ties prefer holds, using
one order independent of $L$. If $V(F,U)=V(F,L)$, the winning hold
must then win at $(F,U)$ too. The program checks both equalities
for each selected hold.

## Independent verification and implementation

The verifier works backwards through **all** slots and matchable
subsets, including repeated sends. If previous admissions cover $C$,
a later send $A$ tests $D=A\setminus C$. Write $p(F,C)$ for the
fresh probability of these marks. Start the terminal branch at
$p(F,C)V(F,C)$. To add a slot maximize over $A$ the sum of its copy
reward $\lambda |A|/b$, the continuation at $C\cup A$, and
$$
 \sum_{\varnothing\ne W\subseteq D}
 p(F\cup W,C\cup(D\setminus W)) V(F\cup W,C\cup(D\setminus W)).
$$
The opening branch includes every outcome on $F\cup A$ except the
agreeing one, already carried by the continuation. Charge $|F|$ once.
These are unconditional masses, so the recursion pays each stopped
outcome once. Check the bound at every state and every probe.
For the selected rows replay full masks through the disagreeing slot,
test equality and return, and check nonnegative stationary frequencies,
all flow equations, unit hold mass and both rates.

Starting from silence, find a capacity point by doubling a positive
slope until the optimal rate equals the expected maximum live matching
size. The finite occupation polygon has this capacity by the
[capacity argument](multi-limit.md) and the full-scan policy. To see
the upper bound directly, in stationary flow complete the marks at
each hold by independent fresh bits. Averaged over holds the completed
mask has the fresh law, since each transition starts with that law and
all adaptive tests reveal only inspected bits. No hold can exceed
the maximum live matching. Thus a finite slope suffices. Test each
chord at its slope. A strictly larger support supplies a point
strictly inside the two endpoint rates. Finitely many deterministic
policy classes suffice. Remove collinear points, then expose each
positive vertex strictly between the adjacent slopes, or above the
last slope for capacity. Any attaining policy there has exactly those
two rates. This also handles different invariant classes at a tie.

The sender scans at the start of chunks of $\lceil r^{-3/2}\rceil$
epochs. It implements probes one per slot, waiting until an epoch
boundary to begin a hold. A changed observation ends the hold after
the whole batch. Restart from this epoch's observations. On silence
continue unchanged by the checked [local equality](multi-graph.md).
If a retry clears during a scan or probe phase, restart the scan.

For the coupling in that proof, no periodic witness tests are needed.
A scan or a response takes boundedly many epochs at fixed graph and
$b$ on a constant mask. Exclude changes during startup and pairs of
changes within this bounded response window. Their total probability
per chunk is $O(r+r^{-3/2}r^2)$. On the remaining paths settled
choices agree with the ideal process outside startup and responses.
Those periods cost a vanishing expected fraction of epochs. The
potential endpoints divided by total elapsed time cost
$O(1/(Er)+\sqrt r)$. These are limiting policies. The self-test
also checks legality for 8,000 physical slots with frequent changes.

## Connected nodes

- Uses [Can a sender keep the same schedule after silence?](../../anchors/return.md)
- Uses [An exact certificate for hidden changes on a matching graph](multi-graph.md)
- Uses [An exact price calculator for any complete matching graph](multi-complete.md)
- Uses [A convergent finite optimization for arbitrary queue histories](multi-limit.md)
- Uses [Two counts price every complete matching graph](multi-uniform.md)
- Uses [Every matchable first probe is tight](../friction/multi-basis.md)
- Enables [How much can perfect change notifications save on an arbitrary graph?](return-flag.md)
- Enables [Adding a relay can more than double the delay needed for a joint win](return-delay.md)
- Enables [A return theorem through rank five for fair exits](return-rank.md)
- Enables [Independent replay of the queue price and report-age results](../oracles/return-audit.md)
- Enables [Can an unchanged queue hide a reason to switch relays?](../../causeways/return.md)
- Enables [How much does a wrong live probability cost?](age-transfer.md)
- [Research index](../../INDEX.md)
