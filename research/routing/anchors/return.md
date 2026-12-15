---
id: "anchor-return"
title: "Can a sender keep the same schedule after silence?"
state: "S0"
track: "anchor"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-16"
depends_on: ["proof-multi-graph", "friction-multi-basis"]
enables: ["friction-return-low", "proof-return-gap", "sea-return-probe", "proof-return-frontier", "causeway-return", "anchor-age"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "anchors/scripts/return_anchors.py", "command": "python anchors/scripts/return_anchors.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Can a sender keep the same schedule after silence?

A redraw may agree with every test the sender makes. Can a schedule
remain optimal when that redraw erases the evidence for an unused relay?
On five independent exits, one optimal schedule delays a send and can
safely forget a fifth label. With three correlated exits, both optimal
schedules at one state fail the return test in two rounds.

Use the [labelled program](../nodes/proofs/multi-graph.md). Failed
relays $F$ hold packets that retry automatically. Working marks $L$
are vacant. A probe tests one unmarked relay using its conditional
law and adds the outcome to the marks. A hold specifies $b$ matchable
subsets of $L$, one per slot, with idling allowed. On a copy it earns
$\lambda$ times the mean number sent per slot minus $|F|$. On a fresh
mask record outcomes through the whole first disagreeing slot, including
opening retries, or through the last slot if there is no disagreement.

Start at $V_0=0$. At $n$ rounds a hold adds the expected $V_{n-1}$
of the fresh marks to its copy reward. A probe takes the conditional
mean of $V_n$ at the two larger states. Maximize over both kinds of
action. A tight action attains this maximum. These are finite Bellman
checks. A round counts one hold, however many probes preceded it.

## 1. Break-even on one relay

With $b=2$, a fair bit and $\lambda=1$, both rounds give values
$-1,0,1$ for failed, unmarked and working. At empty marks the probe
and the idle hold tie. At a failed mark even an idle hold pays for
the retry. On a fresh draw the retry reveals a fair bit, giving
continuation zero.

## 2. A matchable first probe can cost value

Take three sources with neighborhoods $AB,CD,ACE$ and $b=10$.
The assignment $B,D,E$ is feasible. Each of $ABE,CDE$ has only two
available sources. Use independent bits with success probability $s$
and $\lambda=(63/50)(1-s)/s$. At empty marks all five probes tie
in round one. Only $A,B,C,D$ attain the maximum in round two.

| $s$ | $\lambda$ | Loss from probing $E$ first in round two |
|---:|---:|---:|
| $1/4$ | $189/50$ | $243/65536$ |
| $1/2$ | $63/50$ | $359/8000$ |
| $2/3$ | $63/100$ | $24431/9841500$ |
| $9/10$ | $7/50$ | $5427/50000000$ |

For fair bits the optimum rises from $923/1600$ to $3283/3200$.
Forcing $E$ first and then optimizing gives $15697/16000$ in the
second round, reproducing the [first-probe example](../nodes/friction/multi-basis.md).

## 3. Waiting one slot, then filling every source

Take $s=2/3$ in the same graph. At $(F,L)=(A,BCDE)$, **send to
$B,C$ once, then to $B,C,D$ for nine slots** on the copy path.
The first source uses $B$, the second can switch from $C$ to $D$,
and the third then takes $C$. Relay $A$ retries in every slot.
The two-round comparison is exact.

| Copy schedule | Copy reward | Fresh mean of $V_1$ | Total |
|---|---:|---:|---:|
| Delay $D$ one slot | $827/1000$ | $169/486$ | $285461/243000$ |
| Use $BCD$ throughout | $89/100$ | $121/486$ | $27677/24300$ |

An opening disagreement under the first schedule leaves $D$ untested.
The extra continuation outweighs the lost send by $2897/81000$.
On a fresh mask, opening agreement has probability $4/27$ and
agreement through all slots has probability $8/81$. In the latter
case the actual marks are $(A,BCD)$. The same schedule attains
$V_2(A,BCD)=V_2(A,BCDE)$, so the sender need never recheck $E$
to keep this hold tight.

## 4. Full support alone cannot guarantee a return in two rounds

Take neighborhoods $AB,C$ and $b=\lambda=2$. On each fresh draw use
independent fair bits with probability $1/4$, otherwise choose two
working labels uniformly. Each two-live mask has mass $9/32$ and
every other mask has mass $1/32$. With $F$ empty, the chance that
$C$ works falls from $1/2$ given $A$ to $1/10$ given $AB$. Already
$V_1(\varnothing,A)=5/2>2=V_1(\varnothing,AB)$.

At $L=AB$ the only tight second-round actions repeat $A$ or repeat
$B$, both worth $69/16$. Alternating earns $135/32$, and probing $C$
earns $289/80$. The nine possible holds include all idling choices.
If both tests of $A$ agree after a redraw, the new live set is $A$.
Probing $C$ now attains $77/16$. Keeping the hold loses $1/2$.
The only possible recheck, probing $B$, gives $721/160$ and loses
$49/160$. Symmetry gives the same obstruction for the other tight
hold. Thus no tight choice at this state passes the two-round test.
This comparison leaves open whether such a state matters to a
long-run optimal policy.

## Replay

Run [the exact checks](scripts/return_anchors.py) from the routing
directory with `python3 anchors/scripts/return_anchors.py`. The
script enumerates source assignments and optimizes the schedule by
tracking the union already tested on the agreement path. For the
four independent five-label laws, both rounds together check 3,240
unmarked choices for the two inequalities
$V_n(F+i,L)\le V_n(F,L)\le V_n(F,L+i)$, where $+i$ adds a label.
In 104 cases a selected tight hold omits a live mark. The script
replays each of those schedules against all 32 masks and checks
equality at the smaller live set.

## Connected nodes

- Uses [An exact certificate for hidden changes on a matching graph](../nodes/proofs/multi-graph.md)
- Uses [Every matchable first probe is tight](../nodes/friction/multi-basis.md)
- Enables [Every tight solution can be monotone in the live marks](../nodes/friction/return-low.md)
- Enables [A strict gap after a silent redraw on three correlated relays](../nodes/proofs/return-gap.md)
- Enables [The loss from forcing a single probe](../nodes/sea/return-probe.md)
- Enables [When a fifth relay first lowers the price on an asymmetric graph](../nodes/proofs/return-frontier.md)
- Enables [Can an unchanged queue hide a reason to switch relays?](../causeways/return.md)
- Enables [A conflict, a silent entrance and a masked change](age.md)
- [Research index](../INDEX.md)
