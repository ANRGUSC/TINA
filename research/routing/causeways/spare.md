---
id: "causeway-spare"
title: "Why the best use of a spare relay changes at ten slots"
state: "S8"
track: "causeway"
status: "verified"
branch_budget_remaining: null
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-spare", "proof-spare-hidden", "proof-spare-count", "proof-spare-demo", "proof-spare-frontier", "proof-spare-biased", "proof-spare-held", "proof-spare-plateau", "proof-spare-corr", "oracle-spare-policy", "oracle-spare", "proof-spare-joint"]
enables: ["oracle-spare-audit", "anchor-multi"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/HiddenTen.lean", "theorems": ["Routing.HiddenTen.shadow", "Routing.HiddenTen.marks", "Routing.HiddenTen.supports", "Routing.HiddenTen.relaxed", "Routing.HiddenTen.fixed", "Routing.HiddenTen.mixed", "Routing.HiddenTen.either_failure", "Routing.HiddenTen.search", "Routing.HiddenTen.interpolate", "Routing.HiddenTen.floor_five_quarters", "Routing.HiddenTen.at_five_quarters", "Routing.HiddenTen.floor_six_fifths", "Routing.HiddenTen.at_six_fifths", "Routing.HiddenTen.announced", "Routing.HiddenTen.announced_floor", "Routing.HiddenTen.flag_gap"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/SparePrice.lean", "theorems": ["Routing.SparePrice.bounded", "Routing.SparePrice.probe", "Routing.SparePrice.batch", "Routing.SparePrice.fresh", "Routing.SparePrice.short_rows", "Routing.SparePrice.ten_rows", "Routing.SparePrice.up_to_nine", "Routing.SparePrice.floor_short", "Routing.SparePrice.at_ten", "Routing.SparePrice.floor_ten"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/spare_plot.py", "command": "python scripts/experiments/spare_plot.py", "last_exit_code": 0}, {"path": "scripts/experiments/spare_frontier.py", "command": "python scripts/experiments/spare_frontier.py", "last_exit_code": 0}, {"path": "scripts/experiments/spare_policy.py", "command": "python scripts/experiments/spare_policy.py", "last_exit_code": 0}, {"path": "scripts/experiments/spare_oracle.py", "command": "python scripts/experiments/spare_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Why the best use of a spare relay changes at ten slots

Two sources can send through any two of three relays. Suppose the network must deliver at least **five packets every four slots on average**. When each interference pattern lasts for epochs of up to nine slots, the cheapest choices are simple. Pick two relays permanently, or fill as many vacancies as possible in every slot. An initial coin between those strategies meets the target at $107/35$ attempts per delivery. At ten slots a coin between **two waiting rules** attains a lower optimum, $1083/355$.

This example isolates what a sender can learn by watching queues. The mathematics below also covers neighborhoods $AB$ and $BC$, since each pair of relay labels can still be assigned to distinct sources.

## How a packet moves

Start with empty buffers. In each slot each source offers one packet and may wait or transmit to a distinct relay. A full relay rejects a first hop. Every occupied relay, including a newly filled one, then tries its exit once. Success empties it. Failure leaves the packet for an automatic retry next slot. Route changes are free. Count one final successful attempt per residual packet. The two sources can coordinate using past actions and the current contents of the three unit buffers. They have no signal that a link changed.

At the first epoch draw three independent fair bits indicating which exits work. Hold them constant for $b\ge2$ slots. At each later epoch draw a new mask with probability $r$, otherwise copy all bits. Fix $b$, take $r\to0$ and let the number of epochs $E$ satisfy $Er\to\infty$. Thus a typical mask persists for many epochs and we still see many draws. The first slot of **every** epoch is a potential change point. Counting only actual redraw slots would miss the cost of preparing for them.

Let $y$ be expected deliveries per slot and $f$ failed exits per slot. A rejection gives no new information and can be skipped. Every delivered packet then costs two successful hops, so divide $2y+f$ by $y$ to get the price. This is a ratio of expectations. A wait counts against rate, even though it costs no transmission.

## A lower bound that allows any history

Allow policies to vary with $r,E$ and take any convergent subsequence of the finitely many bounded frequencies below. Call an exit attempt a test. Imagine marking each label tested since the latest true draw, without telling the sender. On any slot, after service, write $n$ for the number marked. Every failed mark is a resident and every resident has a failed mark. Write $x=\mathbb E n-2$ at a uniform slot and $B$ for mean marked working labels missed per slot. A fresh label in order of first test is still fair, even if the choice depends on all earlier outcomes. Hence half the marks fail in expectation. Successful attempts are working marks less omissions. The final recovery contributes at most three deliveries, so in the limit
$$
 y+B=f=1+x/2.
$$

Order simultaneous tests before seeing the bits, and append untested labels without looking. Given zero, one or two failures in the first two positions let $w,u,z$ be the probabilities of reaching the third test since the draw. The decision to test it does not depend on its bit. Since $n\le2+\mathbf1_{n=3}$, full marking has probability $L=(w+2u+z)/4\ge x$. The fully marked all-live and all-failed probabilities are $w/8$ and $z/8$. These probabilities are the same in the limit at epoch ends and uniform slots. A mark set changes at most three times per draw.

Let $a$ be the frequency of testing all three on opening. Three residents force that, and openers precede any news about the draw, so $z/8\le a\le w$. For the second inequality, a full opener on a redraw contributes a completed zero-failure prefix with probability $1/4$. The record persists on copies. If $P_j$ is the probability of this record at epoch end and $a_j$ the full-opener probability, $P_j\ge(1-r)P_{j-1}+ra_j/4$. Sum and divide by $Er$. The mean of $P_j$ tends to $w/4$ and endpoint errors vanish. The same argument below applies to a two-failure prefix.

A fully marked all-live slot must miss at least one working label except possibly at the instant of a draw. A fully marked opening without three tests misses at least one. Write $e\ge0$ for mean additional omissions per epoch after the opener, excluding that mandatory all-live charge. Thus
$$
 B\ge w/8,\qquad bB\ge L+(b-1)w/8-a+e\ge x+(b-9)w/8+e.
$$
For $b\le9$ this gives $B\ge x/9$, or $7f\ge9y-2$. At ten slots we will derive all three supporting lines. Only the first, for lower rates, needs the next constraint.

## Why hiding the draw matters

Suppose two residents remain and the third label was tested and works. This has probability $(2u+z)/8$. Follow the policy on a copy, fixing its random seed. If it never uses that vacancy, it misses nine later working slots. Otherwise, on a new draw where the same two residents fail, observations agree up to the decision to test the vacancy. The sender must test it there too. When all three tests are simultaneous the prefix has two failures with probability $1/4$ directly. Three entering residents also force completion. Applying the persistence calculation to these disjoint events gives
$$
 z\ \ge\ (2u+z)/8+z/8-e/9,\qquad 9u\le27z+4e.
$$
The unsuccessful-copy frequency is bounded by $e/[9(1-r)]$ before passage to the limit. This argument works for policies that can idle both sources, skip probes or remember the entire past.

Put $\tau=w+8e$. From $z\le8w$, the last inequality and $u,z\le1$ we have
$$
 4x\le\min(57\tau,\,2+9\tau,\,3+\tau),\qquad80B\ge8x+\tau.
$$
Substitute $B=f-y$ and $x=2(f-1)$ to obtain
$$
 114y\le91f+23,\qquad 360y\le284f+77,\qquad 80y\le56f+27.
$$

## A policy at every corner

Fix an initial pair and use label order to break any remaining ties. **Fixed** always uses the same two vacant-or-retrying labels. **Search** fills as many vacancies as possible, preferring the previous pair if all are vacant. With even one resident all three are tested. For the two waiting rules, start each epoch with two tests including every resident, unless all three retry. Repeat the previous pair if only two were tested in the last epoch. Otherwise omit a previously working label. Only if this opener tested two labels, try the omitted label in slot two under either condition below.

* The trigger fires. **Mixed** fires on exactly one failure. **Either** fires on one or two.
* All three were tested in the preceding epoch and the two opening tests left the same nonempty set of residents as before.

In every slot after opening, including slot two, also serve working labels tested this epoch up to two sends in total. The spare test fits because at least one opening test failed. The second condition preserves service on copies even when a new draw would have called for waiting.

| Policy | $(w,u,z)$ | Deliveries $y$ at ten slots | Failures $f$ |
|---|---|---:|---:|
| Fixed | $(0,0,0)$ | $1$ | $1$ |
| Mixed | $(1/24,1,1/3)$ | $475/384$ | $83/64$ |
| Either | $(1/8,1,1)$ | $839/640$ | $89/64$ |
| Search | $(6/7,1,1)$ | $11/8$ | $83/56$ |

To verify the table, each rule tests at least two, so $x=L$. A copy preserves the marked state and gives no additional omissions. Each rule has $a=w$ because none adds a third label after a clean pair of tests on a fresh opener or on its later copies. Both waiting rules open all three only from three residents, hence $w=z/8$. Mixed can complete a fresh two-failure prefix only from three earlier residents or by confirming exactly two earlier residents after testing all three in the previous epoch. Both events force completion, so the hidden two-failure bound is tight. Either always completes on two failures. Search opens all three exactly after a failure, so $w=L-w/8$. For all four rules $bB=x+(b-9)w/8$. These equations give the entries directly. At most the smaller of two and the live count can receive on working relays per slot, averaging $11/8$. A failed relay can accept at most one packet per draw. Admissions count deliveries including recovery, so capacity is $11/8$.

At ten slots each adjacent pair meets one of the three lines with equality. Choose Mixed with probability $117/142$ and Either with probability $25/142$ once before traffic. This gives $y=5/4$ and $360y=284f+77$. Through nine slots Fixed and Search give the same endpoints as above and meet $7f=9y-2$. Mixing with Search probability $2/3$ attains $5/4$. The ratios on the lower lines increase with $y$, so overshooting the target cannot help. At a strict interior floor mix in vanishing extra Search weight if needed to cover a finite-horizon shortfall.

## Reproduce the example

In the [frontier calculator](../scripts/experiments/spare_frontier.py), the masks 3 and 6 encode $AB$ and $BC$. Schedules `[1]` and `[2]` denote Mixed and Either. The output `t` is attempts per slot. Use Python 3.10 or newer and the pinned Lean 4.19.0 from the routing directory.

```sh
python scripts/experiments/spare_frontier.py --graph 3 6 --slots 10 --floor 5/4
python scripts/experiments/spare_policy.py
python scripts/experiments/spare_oracle.py
cd lean
lake build
lake env lean -DwarningAsError=true Audit/All.lean
```

[HiddenTen.lean](../lean/Causeway/HiddenTen.lean) proves the three lines from the counts, checks the four rows given their count equations and verifies the optimal coin and prices. [SparePrice.lean](../lean/Causeway/SparePrice.lean) gives finite bounds including the short case. [The replay](../scripts/experiments/spare_policy.py) counts actual attempts from labelled queues. [The independent calculation](../scripts/experiments/spare_oracle.py) maximizes one-epoch certificate residuals over small action trees. The probability arguments and limiting constructions here are mathematical proofs in prose. The [general solution](../nodes/proofs/spare-biased.md) handles arbitrary common success probability and all one-spare graphs. The [held comparison](../nodes/proofs/spare-held.md) prices arbitrary centralized decisions with delayed reports and a required hold. The [figure generator](../scripts/experiments/spare_plot.py) draws both delay thresholds.

## Connected nodes

- Uses [When does a first-slot wait save attempts?](../anchors/spare.md)
- Uses [Ten slots without a redraw announcement](../nodes/proofs/spare-hidden.md)
- Uses [What a relay test costs when only one label can be spared](../nodes/proofs/spare-count.md)
- Uses [Two sources at five quarters, with the flag after slot one](../nodes/proofs/spare-demo.md)
- Uses [Exact delivery and transmission cost on a circuit with one spare relay](../nodes/proofs/spare-frontier.md)
- Uses [Exact price on every bipartite graph with one spare relay](../nodes/proofs/spare-biased.md)
- Uses [A short reservation gives the exact price crossing for one spare relay](../nodes/proofs/spare-held.md)
- Uses [At a finite report age, stale information stops saving transmissions](../nodes/proofs/spare-plateau.md)
- Uses [When do fair but correlated exits cost less than three attempts?](../nodes/proofs/spare-corr.md)
- Uses [Replaying the queue schedules on labelled relays](../nodes/oracles/spare-policy.md)
- Uses [A hidden redraw changes the first corner of the one-spare boundary](../nodes/oracles/spare.md)
- Uses [When one queue policy beats every eligible held policy on both measures](../nodes/proofs/spare-joint.md)
- Enables [Independent replay of the waiting rules and price thresholds](../nodes/oracles/spare-audit.md)
- Enables [What can one group learn from another group's retries?](../anchors/multi.md)
- [Research index](../INDEX.md)
