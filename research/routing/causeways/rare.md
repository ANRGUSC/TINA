---
id: "causeway-rare"
title: "When can a local sender lose more often and still deliver more?"
state: "S8"
track: "causeway"
status: "verified"
branch_budget_remaining: null
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-rare-special", "proof-stability", "hybrid-bracket", "proof-rare-general", "proof-slow", "proof-rare-law", "proof-rare-held", "proof-rare-local", "hybrid-rare"]
enables: ["oracle-rare-audit"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/Rare.lean", "theorems": ["Routing.Rare.frozen_gap", "Routing.Rare.repeated_dead", "Routing.Rare.standby", "Routing.Rare.conditional_values", "Routing.Rare.mixed_minimum", "Routing.Rare.unit_minimum", "Routing.Rare.conditional_gaps", "Routing.Rare.exact_queue", "Routing.Rare.signed_controls"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Hybrid/RareBracket.lean", "theorems": ["Routing.RareBracket.coefficients", "Routing.RareBracket.common_scale", "Routing.RareBracket.expand", "Routing.RareBracket.scale_pos", "Routing.RareBracket.feasible", "Routing.RareBracket.endpoints", "Routing.RareBracket.rescale", "Routing.RareBracket.monotone", "Routing.RareBracket.squeeze", "Routing.RareBracket.separation", "Routing.RareBracket.margins", "Routing.RareBracket.strict_signs", "Routing.RareBracket.eighth_bounds", "Routing.RareBracket.eighth_test", "Routing.RareBracket.slope_floor", "Routing.RareBracket.error_constant", "Routing.RareBracket.crossing"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/rare_oracle.py", "command": "python scripts/experiments/rare_oracle.py", "last_exit_code": 0}, {"path": "scripts/experiments/stability.py", "command": "python scripts/experiments/stability.py", "last_exit_code": 0}, {"path": "scripts/experiments/rare_plot.py", "command": "python scripts/experiments/rare_plot.py", "last_exit_code": 0}, {"path": "scripts/experiments/rare_certificate.py", "command": "python scripts/experiments/rare_certificate.py", "last_exit_code": 0}, {"path": "scripts/experiments/rare_crossing.py", "command": "python scripts/experiments/rare_crossing.py", "last_exit_code": 0}]}
extension_hooks: []
---

# When can a local sender lose more often and still deliver more?

A sender with current queue information can lose the head-to-head
comparison more than twice as often as it wins and still deliver more packets
on average. This happens in a three-relay model even against a remote
controller that minimizes expected losses over **all** programs
using its information.

## The experiment

One packet is offered per slot. A, B and C can each hold one packet.
The sender starts on A with empty queues. Switching to another relay
uses the slot and loses the offer. Staying admits it if the queue has
room, and drops it otherwise. After either action every occupied relay
tries to exit. Working exits clear their queues. The others keep
their packets. The run ends with a reliable drain, so minimizing lost
offers maximizes delivery. The count combines setup losses and tail drops.

One epoch lasts three slots. Its mask is the set of working exits.
At each boundary copy the mask with probability $p$ or redraw it
independently with probability $r=1-p$. On each draw, the empty and
all-working masks each have probability $1/32$. Each of the six
others has probability $5/32$. A redraw can reproduce the old mask.
Both controllers know the law and the horizon of $E$ epochs.

* **Held route.** At the start of each epoch choose one relay for all three
  offers. At epoch $t$, use any function of previous commands and all
  exit reports through $t-1$ for A, $t-2$ for B and $t-3$ for C. There is no queue or sink feedback.
  Monitoring starts three epochs before traffic, in stationarity.
* **Local queues.** The class may use the entire history of commands
  and pre-slot queue occupancies. It gets no link reports. Neither
  controller gets redraw flags. Here is the local rule used below.
  Stay on an empty installed relay or when all relays are full. Otherwise take the first
  empty relay in a list initially ordered A, B, C. After each offer, even a switch or rejection,
  move all occupied relays to the front before exit service, preserving
  the order within each group. This [recency rule](../nodes/proofs/queue-epochs.md)
  minimizes expected loss in the high-persistence range used here.

## How much change is enough?

Write $c=Er$. This is the expected number of redraws counting the
boundary into the first traffic epoch. The internal boundaries alone
have expectation $(E-1)r$. Let $p_E$ tie the minimum expected
losses of the two classes. The [finite comparison](../nodes/proofs/segments.md)
proves a single crossing for $E\ge2$. Below $c_E=E(1-p_E)$ the held
controller delivers more in expectation. Above it the queue class wins.

For **every $E\ge4$** the [new bound](../nodes/hybrid/bracket.md) is

$$
 |c_E-c_*|<\frac{3}{8E},\qquad
 0.11517031396631258842<c_*<0.11517031396631258843 .
$$

At $E=100$ the [direct finite calculation](../nodes/oracles/rare.md)
gives $c_{100}\simeq0.115452$, about a 0.11545% chance of a redraw
at each boundary. The limit concerns rare changes during long runs.
It gives no universal percentage for real deployments.

## Why the two ways of winning disagree

Set $r=1/(8E)$ and run both controllers on the same masks. In the
limit a held optimum wins **14.24%** of runs, recency wins **6.48%**
and **79.28%** tie. The average winning margins are 1.008 and 2.419
packets respectively. Recency saves about **0.01337 packets per run**
in expectation.

![Strict win probability and expected packets saved on winning runs, averaged over all runs](../rare.svg)

On a frozen run with only C working, the held sender already knows
to switch to C. Recency tries A and B before finding C. That gives
the held sender one extra delivery. For a different run, let only A work
from startup, then suppose only B works from some boundary onward.
Both senders start that epoch on A. If the held controller keeps A
until the failure report and then chooses B, it loses two offers to
the full queue and one to the switch. Recency puts the first packet
on A, loses the next offer to switching and gets the third through
on B. The stored packet on A is eventually delivered by the drain.

The [paired proof](../nodes/proofs/stability.md) fixes the local
priority above. It covers every held policy whose excess **total**
expected loss goes to zero. Swapping B and C in the initial order
changes those probabilities. With [equal unit report ages](../nodes/proofs/rare-law.md)
even the choice among optimal held policies can matter.

## A short proof route

1. **Use a common baseline.** Subtract three losses for
   each all-dead epoch from both counts. This preserves the gap and
   removes $3E/32$ in expectation. At $p=1$ each class can fill all
   three buffers on a dead mask. The resulting expected costs for
   $E\ge3$ are $12/32$ held and $17/32$ local. The Lean theorem
   `Routing.Rare.frozen_gap` in [Rare.lean](../lean/Causeway/Rare.lean)
   starts the [five packet checks](../nodes/proofs/special.md).
2. **Keep memory between changes.** Blocked queues stay full. Start
   on a dead mask with all queues full and consider one isolated
   redraw with at least four epochs remaining. If its date is
   announced, the best fallback sequence is A, B, C, switching
   to a confirmed working relay as soon as one is reported.
   Its expected centered cost is $91/32$. A sender unaware of
   the date needs one schedule for overlapping windows. For $n$
   consecutive equally likely dates its cost is at least
   $(102-11/n)/32$. [Waiting on C](../nodes/hybrid/standby.md)
   attains the limiting minimum $102/32$.
3. **Compare every competing action.** The [finite held proof](../nodes/hybrid/rare.md)
   keeps 490 possible summaries of the old reports, commands and
   hidden occupancies. For a proposed continuation, evaluate every
   one of three actions in each summary. Each score is at least the
   proposal up to a bounded error and one action attains it to that
   accuracy. Multiply values by the conditional probability of the
   partial reports given the last complete mask. For each report
   take the largest error over memories, sum over partial reports
   and average over that complete mask. For $E\ge5$ and $c\le1/4$,
   the centered held optimum differs from its limit by at most
   $3r/2+(14E+21)r^2$ drops. The [local recurrence](../nodes/proofs/rare-local.md)
   gives a closed form and error at most $139r/256$ for the centered
   queue optimum.
4. **Locate the zero.** After centering, subtract the limiting local
   cost from the limiting held cost and multiply by 32. Its derivative
   exceeds 42 on this interval. Alternating exponential sums of orders
   13 and 14 give opposite signs at the two displayed endpoints.
   The derivative turns the finite error into a distance bound.
   Direct finite checks cover $4\le E<40$.

## Reproduce

From `research/routing` run

```sh
python3 scripts/experiments/rare_certificate.py
python3 scripts/experiments/rare_crossing.py
python3 scripts/experiments/stability.py
python3 scripts/experiments/rare_oracle.py
python3 scripts/verify.py --clean
```

The first [script](../scripts/experiments/rare_certificate.py)
checks the 1,470 comparisons, the [second](../scripts/experiments/rare_crossing.py)
isolates the root and the [third](../scripts/experiments/stability.py)
computes win probabilities. The [fourth](../scripts/experiments/rare_oracle.py)
checks the finite signs, including every horizon from 4 through 39
and the example at 100. The [plot check](../scripts/experiments/rare_plot.py)
compares all four curves to the archived figure. The [full replay](../scripts/verify.py)
also builds Lean and audits every public theorem. Lean verifies packet
and recurrence identities, error propagation, and the arithmetic of
the [endpoint tests](../lean/Hybrid/RareBracket.lean) in `endpoints`.
The theorem `strict_signs` extends the signs to rational inputs inside
the supplied Taylor bounds.
The real limits, interpretation of observations and probability
couplings use written proofs. The full comparison combines those
proofs with Lean and exact Python checks.

## Connected nodes

- Uses [How the five redraw checks connect to packet transitions](../nodes/proofs/special.md)
- Uses [The held route wins more often even when recency loses fewer offers](../nodes/proofs/stability.md)
- Uses [A certified interval for the scaled crossing](../nodes/hybrid/bracket.md)
- Uses [A limiting crossover for every fixed vector of positive report ages](../nodes/proofs/rare-general.md)
- Uses [An old third report can move the limiting crossing](../nodes/proofs/slow.md)
- Uses [A common dead-time law and different chances of winning](../nodes/proofs/rare-law.md)
- Uses [An optimal response to isolated redraws at ages one, two and three](../nodes/proofs/rare-held.md)
- Uses [Exact queue loss and its limit under rare redraws](../nodes/proofs/rare-local.md)
- Uses [A finite error bound from all 1,470 action comparisons](../nodes/hybrid/rare.md)
- Enables [Independent replay and proof boundaries for the fifth cycle](../nodes/oracles/rare-audit.md)
- [Research index](../INDEX.md)
