---
id: "causeway-multi"
title: "Can a retry on one route save attempts on a different route?"
state: "S8"
track: "causeway"
status: "verified"
branch_budget_remaining: null
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-multi", "proof-multi-twin", "proof-multi-cross", "proof-multi-alarm", "proof-multi-limit", "proof-multi-uniform", "proof-multi-graph", "proof-multi-four", "proof-multi-complete", "oracle-multi-return", "sea-multi-drift"]
enables: ["oracle-multi-audit"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/MultiTwin.lean", "theorems": ["Routing.MultiTwin.capacity", "Routing.MultiTwin.advance", "Routing.MultiTwin.length", "Routing.MultiTwin.initial", "Routing.MultiTwin.bounded", "Routing.MultiTwin.probe", "Routing.MultiTwin.mixed", "Routing.MultiTwin.allRows", "Routing.MultiTwin.tight", "Routing.MultiTwin.counts", "Routing.MultiTwin.copy_bound", "Routing.MultiTwin.exceptional", "Routing.MultiTwin.finite", "Routing.MultiTwin.strict"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/multi_plot.py", "command": "python scripts/experiments/multi_plot.py", "last_exit_code": 0}, {"path": "scripts/experiments/multi_twin.py", "command": "python scripts/experiments/multi_twin.py", "last_exit_code": 0}, {"path": "scripts/experiments/multi_complete.py", "command": "python scripts/experiments/multi_complete.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Can a retry on one route save attempts on a different route?

Two groups have no links between them. The only thing they share is **when** interference may change. A packet stuck in one group can tell the other group when to skip a risky transmission. A third automatic retry can matter even after two observations from each group.

## The experiment

Each group has two sources and three relays. Either source can send one packet to any relay in its group each slot. The choices must use distinct relays. A source may skip its offer. Sending costs one attempt, even if the relay's single place is already full. Next, every full relay attempts its exit once. Success empties it and failure leaves it full. Start empty and drain each remaining packet in one successful attempt after traffic.

Run $E$ epochs of ten slots. Initially draw six independent fair bits, one per exit. Each bit says whether that exit works throughout the epoch. At each boundary independently redraw **all six** with probability $r$, otherwise copy them. A single controller sees all queues before every slot, remembers its decisions and can change them freely. It gets no redraw signal. After a test the next queue observation tells it whether the exit worked.

Let $y$ be expected deliveries and $t$ expected attempts per traffic slot. Then $f=t-2y$ counts failed exits and rejected first hops per slot. Maximize $G=\lambda y-f$ at $\lambda=63/50$. This slope picks out a point on the minimum-cost curve. Every policy with rate $y'>0$ and score at most $G$ costs at least $2+\lambda-G/y'$ attempts per delivery. We take $r\to0$ with $Er\to\infty$.

| Information or rule | Limiting score |
|---|---:|
| Separate independent clocks, optimal | $67/128$ |
| Common clock, compare two tests in each group | $4191/8000$ |
| Common clock, optimal | $222785631931/425264384000$ |
| Common clock announced just after opening, optimal | $131/250$ |

With three full queues the two-test comparison still retries all three. It ignores the outcome of one predetermined retry only when deciding whether a redraw occurred. The third observation adds only $252763/425264384000$ over the two-test rule. Its importance is structural. Ignoring a compulsory retry can change the optimal choice.

## Run the policy

1. Remember a pair of labels in each group initially. In slot one test the remembered labels. If remembering three, leave one previously working label out when possible. A full relay tests itself, so three failures force three tests.
2. After a two-test opening, test the omitted relay in slot two if exactly one test failed. Also test it if this group entered with three remembered labels and two full queues **and every opening test in both groups repeated its old outcome**.
3. In slot two use remaining positions for working labels already tested. Through slot ten serve as many tested working labels as possible. Remember the tested set for next time, keeping just a pair if all three worked.

For the [anchor case](../anchors/multi.md), start an epoch with two failures out of three known labels on the left and three out of three on the right. Call that $(32,33)$. Slot one brings five automatic retries. A fresh draw mimics every old failure with probability $1/32$. Comparing only four gives $1/16$. If just the last retry succeeds, the full rule knows a draw happened and skips the left spare. On an actual copy the spare still works and the rule uses it in slot two.

## Check both directions

For analysis mark each exit tested since the last redraw. Let $nk$ mean $n$ marks with $k$ failures in one group. The sender need not know that count. The policy settles in $20,22,30,31,32,33$ on each side after one epoch. In $30$ all three successes are marked, but the controller remembers only a pair and acts as in $20$. Copies preserve the counts. On a copy, one group's deliveries credited on admission and its failures per slot are
$$
 a(nk)=\min(2,n-k)-\tfrac1{10}\mathbf1_{nk\in\{31,32\}},\qquad k .
$$
Crediting on admission works over the full run because of the final drain. Write $Q$ for the sum of $\lambda a-k$ across groups. Enumerate the 64 fresh masks from each settled pair using steps 1–3. This gives the transition probabilities $P$. Solve
$$
 G+V(s)=Q(s)+\sum_u P(s,u)V(u)
$$
with the potential $V$ normalized to mean zero after the initial epoch. This is the system in [multi_twin.py](../scripts/experiments/multi_twin.py). On each epoch after startup the expected change of $V/r$ equals $G-Q(s)$. Summing cancels interior terms. The bounded endpoint error per epoch is $O(1/(Er))$. Initial and redraw epochs change the actual average score by $O(1/E+r)$. Solving for deliveries and failures separately gives $y=20551811737/8505287680$ and $f=2143957015/850528768$.

**Why no other history-dependent rule wins.** Fix the past, including previous redraw times and private coins. Untested bits since the last draw are still fair and independent. Extend $V$ to all 100 count pairs by averaging over tests to reach two marks, then a third at $21$. The following two finite checks suffice.

* A new test cannot raise the mean potential. Check the 120 choices of a pair and a group with a label left to test.
* Consider the hypothetical copy path when it adds no marks. In one group with $j=n-k$ known working labels, let $x$ be how many it uses on opening and $z$ how many more distinct labels it uses in slot two. Its total admissions are at most $x+\min(2,x+z)+8\min(2,j)$. Every failure retries throughout. Use these bounds to form the two groups' copy score $R$. On a fresh draw expose all $k+x$ opening tests in each group. On a joint match the sender must also make the same $z$ new tests in each group. On any mismatch stop the calculation after opening. Further tests cannot increase the mean. Call this upper bound on fresh continuation $W$. All 1,089 profiles satisfy $R+W\le G+V(s)$, with equality available at every settled pair.

To reproduce the count, each group has 33 choices of $(n,k,x,z)$ with $0\le k\le n\le 3$, $x,z\in\{0,1,2\}$ and $x+z\le n-k$. Write $H(s,z)$ for the mean of $V$ after $z_i$ new fair tests per side. Set $b_i=k_i+x_i$ and $m_i=(b_i,k_i)$. The correction for an indistinguishable redraw is
$$
 W=H(\varnothing,b)+2^{-b_1-b_2}\big[H(m,z)-V(m)\big].
$$
With an announcement omit this correction on a fresh draw.

For the proposed rule the bound $W$ is exact. After a mismatch the only additional tests start at $21$, where averaging the potential gives equality (the Lean lemma `mixed`). On a joint match the forced slot-two tests are exactly the ones it makes.

If the hypothetical copy would add a mark, set $W=0$ since the mean after fresh tests is at most the empty potential zero. In either case the expected change of $V/r$ is at most $W-V(s)$. Charge a bounded error for each redraw and each copy adding a mark. There are at most six such copies per draw. The same cancellation now gives an upper bound for every policy, including those that idle. Rejections add cost without revealing any extra information.

[MultiTwin.lean](../lean/Causeway/MultiTwin.lean) checks the rational potential, tests, profiles, equality and finite telescoping bound using [MultiDrift.lean](../lean/Sea/MultiDrift.lean). For integer branch weights $p\ge0,q>0$ and $r=q/(p+q)$, the formal bound on the average score in this relaxed history model is $G+7(20+G)r+14/(Er)+6(20+G)/E$. The interpretation of observations and the limiting argument are mathematical proofs. The [full derivation](../nodes/proofs/multi-twin.md) gives the numeric potential and the benchmark calculations.

## Reproduce and extend

From the routing directory run

```sh
python anchors/scripts/multi_anchors.py
python scripts/experiments/multi_twin.py
cd lean
lake build Causeway.MultiTwin
```

The [general graph comparison](../nodes/proofs/multi-cross.md) uses the entire price curve to locate an age beyond which both rate and price favor queues. The [monitor bound](../nodes/proofs/multi-alarm.md) quantifies how close many queues can come to a perfect announcement.

The [mixed-age test](../nodes/proofs/multi-mixed.md) identifies which reports matter to the held capacity. For the separate four-relay example, [rebuild the plot](../scripts/experiments/multi_plot.py) or [compute the price curve](../scripts/experiments/multi_complete.py).

## Connected nodes

- Uses [What can one group learn from another group's retries?](../anchors/multi.md)
- Uses [The value of a third automatic retry on a shared clock](../nodes/proofs/multi-twin.md)
- Uses [A joint advantage before one mean redraw interval on any matching graph](../nodes/proofs/multi-cross.md)
- Uses [How much can a whole graph gain from being told that interference changed?](../nodes/proofs/multi-alarm.md)
- Uses [A convergent finite optimization for arbitrary queue histories](../nodes/proofs/multi-limit.md)
- Uses [Two counts price every complete matching graph](../nodes/proofs/multi-uniform.md)
- Uses [An exact certificate for hidden changes on a matching graph](../nodes/proofs/multi-graph.md)
- Uses [When to try the fourth relay](../nodes/proofs/multi-four.md)
- Uses [An exact price calculator for any complete matching graph](../nodes/proofs/multi-complete.md)
- Uses [Does a silent redraw reveal too much to the optimizer?](../nodes/oracles/multi-return.md)
- Uses [A finite upper bound from the first slot that reveals a redraw](../nodes/sea/multi-drift.md)
- Enables [Independent replay of the shared and mixed observations](../nodes/oracles/multi-audit.md)
- [Research index](../INDEX.md)
