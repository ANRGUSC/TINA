---
id: "anchor-multi"
title: "What can one group learn from another group's retries?"
state: "S0"
track: "anchor"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["causeway-spare", "proof-spare-circuits", "proof-spare-side"]
enables: ["sea-multi-drift", "proof-multi-twin", "proof-multi-limit", "oracle-multi-return", "causeway-multi"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "anchors/scripts/multi_anchors.py", "command": "python anchors/scripts/multi_anchors.py", "last_exit_code": 0}]}
extension_hooks: []
---

# What can one group learn from another group's retries?

Two disjoint groups each have two sources and three relays. At ten slots per epoch,
a shared redraw clock lets their controller beat the sum of the isolated optima.
Even the third retry in a completely full group can improve the other group's
decision. A separate four-relay example tests when to delay a send.

Use the [one-spare packet rules](../causeways/spare.md). Each source offers one
packet per slot and may wait. Sends within each group must use distinct relays.
Each send costs one attempt, even on rejection by a full relay. We send only to
vacancies. Every occupied relay, including a newly filled one, then attempts its
exit once. A failure leaves the packet for automatic retry. Start empty and
count one successful exit per final resident. The controller sees all queues
before each action and may change assignments freely.

Draw independent fair exit bits initially. Every $b$ slots, redraw the whole
mask independently with probability $r$ and otherwise copy it. Separate
clocks make these redraw decisions independently per group.
Take $r\to0$ and $Er\to\infty$ over $E$
epochs. Write $y,t$ for total expected deliveries and attempts per slot.
Then $f=t-2y$ counts failed exits per slot for these policies, including all
retries. Tests 1–3 compare the total support $V=(63/50)y-f$ on two copies
of $K_{2,3}$. Larger values are better.

## 1. Separate clocks, announced redraws and the nine-slot boundary

With independent clocks, either group can simulate the other's entire random
environment privately. On a common clock this simulation works given a redraw
flag **after** each opening slot. Choose both opening actions first, then
use the flag to update the simulated exits. The [component reduction](../nodes/proofs/spare-circuits.md)
and [single-group prices](../nodes/proofs/spare-side.md) therefore give the
following optima at $b=10$.

| Information | Total $y$ | Total $f$ | Total $V$ |
|---|---:|---:|---:|
| Independent clocks | $475/192$ | $83/32$ | $67/128$ |
| Common clock with flags | $12/5$ | $5/2$ | $131/250$ |

At $b=9$, even with flags, each group's minimum failure cost has slopes
$1$ and $9/7$ on either side of rate one. Since $1<63/50<9/7$, operating a
fixed pair in each group attains $V=13/25$ with either clock and any of these
observations.

## 2. Two observations per group and a failure of independence

Each group remembers its residents and up to two working labels from the
last epoch. Start with pair $AB$ and no alarm. Use label order to break ties. Open with
two tests including all residents, unless all three must retry. Fill the
remaining places from remembered working labels. Compare the first two
tested labels in the other group with their old outcomes. Choose those
labels before seeing any fresh bits. A change raises an alarm.

In slot two test the omitted label if exactly one opening test failed.
Also test it if the group entered with two residents and a known working
third label, both residents failed again and the alarm stayed silent.
Throughout slots two to ten serve working labels tested this epoch up to
two sends per slot including the extra test. If all three labels work
remember just two.

Write $nh$ for $n$ remembered labels including $h$ residents. The settled
copy rewards and fresh stationary masses below use $d=\Pr(33)$.

| State | Deliveries per copy epoch | Failures per copy epoch | Mass |
|---|---:|---:|---:|
| $20$ | 20 | 0 | $1/4-d/8$ |
| $22$ | 0 | 20 | $1/4-2d$ |
| $31$ | 19 | 10 | $1/4+d/8$ |
| $32$ | 9 | 20 | $1/4+d$ |
| $33$ | 0 | 30 | $d$ |

On a redraw the first two tests fail together with probability $1/4$.
Completing this prefix gives $32$ and $33$ with equal probability. A
one-failure prefix always triggers, contributing $1/4$ each to $31$ and
$32$. A clean pair reaches the third test only from $33$. These facts give
the masses and the per-group rates
$$
 y_1=6/5+71d/80,\qquad f_1=5/4+9d/8.
$$
Write $c=\Pr(32)=1/4+d$. The other pair reproduces its outcomes on a
redraw with probability $1/4$ conditional on the past. Thus
$8d=d+c/4$, giving $d=1/108$ and **$V=4191/8000$**.
Ignoring changes gives $8d=d+c$. Using the true flag gives $8d=d$.
These recover the two controls.

The two alarms cannot be replaced by independent coins in the joint law.
From $(32,32)$ all six fresh failures force both groups to test the
omitted label and reach $(33,33)$ with probability $1/64$. Independent
silence coins would give $(1/4\cdot1/4\cdot1/2)^2=1/1024$.

## 3. Listening to every automatic retry

Now compare **all** opening tests in the other group. From $(32,33)$ a
third retry that clears while the other two fail tells the first group to
stop if both its residents failed again. The fresh transition to $(33,32)$
drops from $1/64$ to zero. Let $p=\Pr(32,33)$ in this order under the new
policy. On a fresh draw from this state the second opener looks unchanged
to the first group with probability $1/8$, giving
$$
 7d=c/4-p/8,\qquad d=1/108-p/54,\qquad
 V=4191/8000+p/4000.
$$
Solving the 25 joint balance equations gives $p=252763/106316096$.
Together with the flag upper bound this verifies and strengthens the
proposed bracket for a common hidden clock.
$$
 \frac{4191}{8000}
 < \frac{222785631931}{425264384000}
 \le \sup_\pi V
 \le \frac{131}{250}.
$$
This policy attains the stronger lower bound. The replay alone does not
prove its optimality.

## 4. A fourth relay and a failed interpolation

On $K_{2,4}$ start with $AB$. Full search opens by sending to the remembered
working labels, up to two. Thereafter serve the working labels tested this
epoch and use spare sends to test new labels until two work or all four have
been tested. Keep at most two working labels. Try one change. **When three
residents enter, let both sources wait on opening.** All three retries still
run. Resume search in slot two. For $b\ge3$ either rule settles within the
epoch.

| Initial test count | Fresh counts for $0,1,2,3,4$ final residents out of 16 masks |
|---|---|
| 2 | $4,4,3,4,1$ |
| 3 | $2,6,3,4,1$ |
| 4 | $1,4,6,4,1$ |

In order of entering resident count, full search opens with $2,3,4,4,4$
tests. Waiting changes this to $2,3,4,3,4$. The corresponding stationary
laws are $(9/91,2/7,63/208,1/4,1/16)$ and
$(11/91,9/28,51/208,1/4,1/16)$. Waiting loses a single delivery on
each copy entered with three residents.

| Policy | $y$ | $f$ |
|---|---:|---:|
| Full search restricted to three labels | $11/8$ | $83/56$ |
| Full search on four labels | $13/8$ | $1377/728$ |
| Wait with three residents | $13/8-1/(4b)$ | $1319/728$ |

At $y=3/2$ compare the equal mixture of the two full searches with an
initial coin choosing waiting with probability $b/[2(b-1)]$ and three-label
search otherwise. The latter saves $(29b-149)/[728(b-1)]$ attempts per
slot. It loses $1/728$ at $b=5$, saves $5/728$ at $b=6$ and saves
**$47/2184$ at $b=10$**. The proposed line between full searches thus
fails from six slots onward.

## Replay

Run [the exact checks](scripts/multi_anchors.py) from the routing directory
with `python3 anchors/scripts/multi_anchors.py`. The script checks all 169 pairs
of labelled memories against all 64 fresh masks, verifies copy rewards and
solves for stationary masses using rational arithmetic. It checks the
four-relay comparison at $b=3,5,6,9,10,17,18$.

Copies preserve these memories. An all-live redraw resets the counts from
every starting state, so startup contributes $O(1/(Er))$ to mean rates.
Redraw epochs have bounded rewards and expected fraction at most $r+1/E$.
The bounded terminal drain vanishes after division by $bE$.

## Connected nodes

- Uses [Why the best use of a spare relay changes at ten slots](../causeways/spare.md)
- Uses [One spare on a graph](../nodes/proofs/spare-circuits.md)
- Uses [What a fixed relay tells the competing sources](../nodes/proofs/spare-side.md)
- Enables [A finite upper bound from the first slot that reveals a redraw](../nodes/sea/multi-drift.md)
- Enables [The value of a third automatic retry on a shared clock](../nodes/proofs/multi-twin.md)
- Enables [A convergent finite optimization for arbitrary queue histories](../nodes/proofs/multi-limit.md)
- Enables [Does a silent redraw reveal too much to the optimizer?](../nodes/oracles/multi-return.md)
- Enables [Can a retry on one route save attempts on a different route?](../causeways/multi.md)
- [Research index](../INDEX.md)
