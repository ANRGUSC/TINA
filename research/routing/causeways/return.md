---
id: "causeway-return"
title: "Can an unchanged queue hide a reason to switch relays?"
state: "S8"
track: "causeway"
status: "verified"
branch_budget_remaining: null
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-return", "proof-return-gap", "proof-return-flag", "proof-return-frontier", "oracle-return", "friction-return-low", "friction-return-completion", "proof-return-rank"]
enables: ["oracle-return-audit"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/ReturnExample.lean", "theorems": ["Routing.ReturnExample.positive", "Routing.ReturnExample.roundOne", "Routing.ReturnExample.roundTwo", "Routing.ReturnExample.atPair", "Routing.ReturnExample.failedReturn", "Routing.ReturnExample.losses"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "anchors/scripts/return_anchors.py", "command": "python anchors/scripts/return_anchors.py", "last_exit_code": 0}, {"path": "scripts/experiments/return_gap.py", "command": "python scripts/experiments/return_gap.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Can an unchanged queue hide a reason to switch relays?

A source can send to $A$ or $B$. Another source can send only to
$C$. Both $A$ and $B$ worked when last tested. For two slots the first
source uses only $A$, which still works. Should the second source try
$C$? The answer can depend on whether the environment changed in the
meantime, even though the sender saw exactly the same queues.

## What the sender sees

Each source has one offer per slot and may wait. It can send to a vacant
relay. Every occupied relay, including a newly filled one, tries its exit.
Success empties the relay. A failed packet stays for automatic retry.
The sender sees the queues before each slot. Within an epoch each relay's
exit always gives the same result. At the next boundary all exits either
keep their bits or redraw together, without an announcement.

With terminal recovery each admission counts as a delivery. Write $y$
for deliveries and $f$ for failed exits per slot in expectation. We
score $2y-f$. On a fresh draw, toss three independent fair bits with
probability $1/4$. Otherwise choose two working relays uniformly.
Each particular pair has probability $9/32$ and every other mask has
probability $1/32$. Thus
$$
 \Pr(C\text{ works}\mid A,B\text{ work})=1/10,\qquad
 \Pr(C\text{ works}\mid A\text{ works})=1/2.
$$
The first probability applies when both tests are current. The second
applies when a silent redraw has erased the evidence about $B$.

## Check the decision with two rounds left

Use two slots per epoch. The [finite calculation](../anchors/return.md)
counts a round each time the sender commits to a **hold**, a schedule
for a copied epoch. It earns the copy score. On a fresh draw, discard all earlier marks and collect
the marks revealed through the first disagreeing slot, or both slots
if all results agree. Add the expected value for one fewer round at
these new marks. Before a hold the calculation also allows a **probe**
of an unmarked relay, using its current conditional law and retaining
the same number of rounds. A probe earns no separate score. The value at zero rounds is zero.

Start with no failures and both $A,B$ marked working. Holding $A,A$
earns two. On a redraw $A$ works with probability $5/8$. The one-round
values after observing success or failure are $5/2$ and $2$, respectively.
So this choice earns $2+(5/8)(5/2)+(3/8)2=69/16$.

| Current working marks, no failures | Action | Two-round value |
|---|---|---:|
| $AB$ | Repeat either label | $69/16$ |
| $AB$ | Alternate labels | $135/32$ |
| $AB$ | Probe $C$ | $289/80$ |
| $A$ | Repeat $A$ | $69/16$ |
| $A$ | Recheck $B$ | $721/160$ |
| $A$ | Probe $C$ | $77/16$ |

For the return test compare both states at the same depth, with two rounds remaining at each. Only the repeated holds are optimal at $AB$. After a silent redraw
under $A,A$, keeping that hold loses $1/2$. Testing the missing label
$B$ before deciding loses $49/160$ even with optimal decisions afterward.
Exchanging $A$ and $B$ covers the other optimal hold. **Neither hold
passes the return test at this state.** To infer a long-run loss one
must also establish how often a good policy faces this choice.

## What happens over a long run?

Let $r$ be the independent redraw probability at every boundary. Take $E$ epochs with $r\to0$ and $Er\to\infty$. A labelled optimization can choose its next step using the marks since the latest true draw, even if no observation revealed when that draw happened. The actual sender sees only the queues and remembers its actions.

With this same three-relay law, [the long-run calculation](../nodes/proofs/return-gap.md) shows equality for two through nine slots. At ten slots the sender can no longer avoid the loss. The hidden optimum is $285/128$ and the unrestricted labelled calculation exceeds it by $3/5120$. This is a difference measured in the score $2y-f$. At the shared delivery floor $7809/5120$ the resulting error in price is at least $1/2603$ attempts per delivery.

For [independent exits at this rank](../nodes/proofs/return-rank.md) with a common live probability the ambiguous history can never invalidate an optimal hold. The [price guarantee](../nodes/proofs/return-flag.md) compares queue observations to receiving a change flag after each opening. The [asymmetric calculator](../nodes/proofs/return-frontier.md) checks exact schedules at each supporting price.

## Reproduce the example

[ReturnExample.lean](../lean/Causeway/ReturnExample.lean) checks both
Bellman maxima in all 27 marked states. It uses units of $1/1920$,
multiplies probe values by the conditional weight denominator and
sums the eight fresh outcomes for holds. Each state has an attaining
action. The separate checks at $AB$ cover all nine schedules, including
idles, and every possible first recheck after silence.

Run the [independent Python calculation](../anchors/scripts/return_anchors.py)
and Lean from the routing directory.

```sh
python3 anchors/scripts/return_anchors.py
cd lean
lake build Causeway.ReturnExample
```

## Connected nodes

- Uses [Can a sender keep the same schedule after silence?](../anchors/return.md)
- Uses [A strict gap after a silent redraw on three correlated relays](../nodes/proofs/return-gap.md)
- Uses [How much can perfect change notifications save on an arbitrary graph?](../nodes/proofs/return-flag.md)
- Uses [When a fifth relay first lowers the price on an asymmetric graph](../nodes/proofs/return-frontier.md)
- Uses [When a failed resident is worth more than a working relay](../nodes/oracles/return.md)
- Uses [Every tight solution can be monotone in the live marks](../nodes/friction/return-low.md)
- Uses [Every costless test set can be extended to a basis at no loss](../nodes/friction/return-completion.md)
- Uses [A return theorem through rank five for fair exits](../nodes/proofs/return-rank.md)
- Enables [Independent replay of the queue price and report-age results](../nodes/oracles/return-audit.md)
- [Research index](../INDEX.md)
