---
id: "friction-multi-basis"
title: "Every matchable first probe is tight"
state: "S5"
track: "hybrid"
status: "refuted"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-multi-graph"]
enables: ["anchor-return", "proof-return-frontier", "oracle-return", "friction-return-completion"]
refuted_by: ["oracle-multi-return"]
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/multi_oracle.py", "command": "python scripts/experiments/multi_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Every matchable first probe is tight

**Refuted claim.** At empty marks, every singleton covered by a
matching is a tight probe in the hidden-redraw Bellman equations.
Thus one could begin with any specified matchable label without
losing continuation value.

Take the three source neighborhoods $AB,CD,ACE$, ten slots per epoch,
independent fair exits on a common redraw and the objective
$(63/50)y-f$. Use the [matching queues](../proofs/matching-queue.md)
with free changes, waiting and mandatory retries. Relay $E$ alone is
matchable. It also belongs to the maximum matching using $B,D,E$.
The triples $ABE$ and $CDE$ each have only two available sources.

## A strict gap in two rounds

Start the hold-and-probe recursion of the
[graph model](../proofs/multi-graph.md) at $V_0=0$. A hold earns its
per-slot copy reward and uses $V_{n-1}$ at the first disagreeing
batch on a fresh mask, or at the end on agreement. An immediate
probe uses $V_n$ on the two larger marked sets. Maximize over both
kinds of action, working downwards in the number of marks within
each round.

| Rounds $n$ | $V_n(\varnothing,\varnothing)$ | Probe $E$ first, then optimize |
|---:|---:|---:|
| 1 | $923/1600$ | $923/1600$ |
| 2 | $3283/3200$ | $15697/16000$ |

The last column averages $V_n(\{E\},\varnothing)$ and
$V_n(\varnothing,\{E\})$. The loss at two rounds is **$359/8000$**.
The restricted controller has the same subsequent choices as the
unrestricted one. A failure of $E$ forces a retry on every copy
and a test at the next redraw opening. Its effect can first appear in a
continuation beyond the initial round.

## The stationary check

The [exact calculation](../../scripts/experiments/multi_oracle.py)
also verifies a normalized solution of all labelled Bellman equations
at gain $1069/2400$. In this solution the four probes $A,B,C,D$ are
tight at empty marks, whereas
$$
 V(\varnothing,\varnothing)
 -\tfrac12\left[V(\{E\},\varnothing)+V(\varnothing,\{E\})\right]
 =\frac{178219467067}{1549223643750}>\frac1{10}.
$$
This is a loss of **bias**, the value of the starting state after
removing the long-run gain. It disproves the claimed equality. A
single intervention at startup can have vanishing effect on the
long-run average. The calculation makes no claim of a strict loss
in limiting support from requiring just that one startup test.

## Connected nodes

- Uses [An exact certificate for hidden changes on a matching graph](../proofs/multi-graph.md)
- Enables [Can a sender keep the same schedule after silence?](../../anchors/return.md)
- Enables [When a fifth relay first lowers the price on an asymmetric graph](../proofs/return-frontier.md)
- Enables [When a failed resident is worth more than a working relay](../oracles/return.md)
- Enables [Every costless test set can be extended to a basis at no loss](return-completion.md)
- Refuted by [Does a silent redraw reveal too much to the optimizer?](../oracles/multi-return.md)
- [Research index](../../INDEX.md)
