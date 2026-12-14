---
id: "proof-rate-special"
title: "From packet transitions to two optimal private coins"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-rate", "proof-pooled-floor", "proof-frozen", "sea-rate-dual", "proof-rate-frozen"]
enables: ["proof-rate-frontier", "causeway-rate"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/Rate.lean", "theorems": ["Routing.Rate.represent", "Routing.Rate.all_queues", "Routing.Rate.deterministic", "Routing.Rate.support3", "Routing.Rate.all_mixtures", "Routing.Rate.queue_infeasible", "Routing.Rate.queue_values", "Routing.Rate.queue_attained", "Routing.Rate.one_command", "Routing.Rate.held_three", "Routing.Rate.on_dead", "Routing.Rate.held_values", "Routing.Rate.held_optimum", "Routing.Rate.frozen_probe", "Routing.Rate.redraw_probe", "Routing.Rate.two_epoch_points", "Routing.Rate.before_bound", "Routing.Rate.before_value", "Routing.Rate.queue_six", "Routing.Rate.frozen_lower", "Routing.Rate.frozen_attained", "Routing.Rate.left_endpoints", "Routing.Rate.redraw_coins"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# From packet transitions to two optimal private coins

**The independent coin strictly saves attempts on three offers.**
With a delivery requirement of $3/4$ of all offers, its queue cost
is $575/216$ against $107/40$ for the best feasible deterministic rule.
On six frozen offers, the optimal queue coin pays $1115/411$.
[Rate.lean](../../lean/Causeway/Rate.lean) derives both bounds from
slot transitions and checks the attaining policies.

Use the [delivery controls](../../anchors/rate.md) with empty queues
and A installed. Write $(y,t)=32(\mathbb E Y,\mathbb E T)$ except
where a different scale is indicated. The program observes its own
past actions and all pre-offer queue vectors. A private seed is
independent of traffic. The [recovery counters](floor.md) give one
delivery and one more attempt to each remaining resident.

## Three offers

Before the second decision the sender knows A's bit if it stayed
first. On a change it still knows no bit. At the third decision
the sender that stayed first still knows just A's bit, since a
change on slot two made no admission. After changing first, it can
learn the new route's bit only by staying second.

Thus every history policy has a representation by five route labels.
One specifies the first action. Two specify second actions after a
failure or otherwise. Two specify third actions after an observed
failure or otherwise. The labels can be chosen separately for each
fixed policy. The theorem `represent` proves equality of terminal
packet states for all masks. Theorem `all_queues` checks the $3^5$
label assignments and gives
$$
 y\le80,\qquad 67y\le24t+224,\qquad
 y\ge72\ \Longrightarrow\ y=80\ \text{and}\ t\ge214.
$$
Changing twice then staying gives $(32,80)$. Trying the least
occupied relay, staying on ties and preferring A, B, C otherwise,
gives $(80,214)$. The [supporting line](../sea/rate-dual.md) and
weights $8,40$ give the optimal ratio at $y\ge72$.
Theorems `deterministic`, `all_mixtures` and `queue_attained`
establish the strict saving. Theorem `queue_infeasible` rules out
the $9/10$ floor for any such mixture.

At $p=0$ the held sender's monitoring information is independent
of the one traffic mask. Its first command has some distribution
over the three routes. Theorems `one_command` and `held_three`
check all such finite rational distributions. Switching gives
$(48,144)$ and staying gives $(64,208)$. The minimum ratio at
$1/2$ is three. The $3/4$ floor is infeasible.

## Six frozen offers

When reports reveal the fixed mask, the held rule stays on live A
or switches to a live relay and keeps it. With no live relay it holds
B then A. Theorem `on_dead` checks both complete ledgers for this case
and the alternative AA. Theorem `held_optimum` compares all nine command
pairs on each mask at the common price $355/173$, then sums the
inequalities. The same rule achieves maximum $y=173$ and minimum
$t/y=355/173$.

For queues write $D$ for setup losses plus rejections. At a prefix
let $T'$ be attempts so far plus one per current resident. Consider
the score $137T'+380D$. With $k$ residents on a frozen mask, each
is blocked and will retry every remaining slot. The score rises by
at least $274+137k$ per slot. An admission costs two attempts counting
the new packet's eventual success, while losing an offer costs at
least 380 score units.

Before the first success all compatible masks follow the all-dead
history. For each possible command, split off the masks giving the
first success now. Charge their actual score through that slot and
the preceding lower bound for each later slot. Recurse only on the
remaining masks with the updated all-dead state. Minimize over
commands **after** summing these branches. Theorem `before_bound`
proves this recursion is a lower bound for every history policy.
Theorem `before_value` evaluates it at 71760 including the factor
of 32. Using $D+Y=6$ and the [frozen loss bound](frozen.md),
`queue_six` gives
$$
 y\le169,\qquad 380y\le137t+1200.
$$
Theorems `frozen_lower` and `frozen_attained` certify the mixture
of $(32,80)$ and $(169,460)$ with respective weights $25,112$ at
$y\ge144$. The upper bound on $y$ also excludes $9/10$.

## Which slot changes when a redraw is possible?

Start with the least-occupied rule above, changing whenever all
queues are full. If C is installed at slot five, A and B had
both failed and the change to C used slot four. The number of A
and B residents that cleared during that change is visible. If
at least $k$ cleared, switch to one of these newly live exits,
preferring A. Otherwise keep C. Resume the base rule on slot six.
The choice $k=3$ always keeps C in this situation.

| Threshold $k$ | $(y,t)$ at $p=1$ | $8192(\mathbb E Y,\mathbb E T)$ at $p=15/16$ | $1024(\mathbb E Y,\mathbb E T)$ at $p=1/2$ |
|---:|---:|---:|---:|
| 1 | $(169,460)$ | $(42991,117337)$ | $(5135,14297)$ |
| 2 | $(169,460)$ | $(43021,117457)$ | $(5165,14417)$ |
| 3 | $(169,460)$ | $(43024,117493)$ | $(5168,14453)$ |

Theorems `frozen_probe`, `redraw_probe` and `two_epoch_points`
replay the copy and independent-draw branches. Both use the same
queue policy. The second draw can repeat the first.

At $p=15/16$ use $k=1$ with probability $28672/34799$ and send only
the last offer otherwise. At $p=1/2$ use $k=1$ with probability
$2048/2575$ and otherwise change routes B, C, A before trying the
least occupied relay on the last three offers. Theorem `redraw_coins`
checks mean deliveries of $9/2$ and respective costs $94666/34799$
and $513893/185400$. For these two positive redraw probabilities
Lean checks attainability. The lower bounds come from the
[finite policy calculation](../../anchors/scripts/rate_anchors.py).

## Connected nodes

- Uses [When can a private coin save attempts?](../../anchors/rate.md)
- Uses [Five halves is sharp only with at most one delivery](floor.md)
- Uses [How many offers make a frozen report useful?](frozen.md)
- Uses [One supporting line certifies a delivery floor](../sea/rate-dual.md)
- Uses [Exact attempt costs at every frozen delivery floor](rate-frozen.md)
- Enables [An exact finite optimizer for a required delivery rate](rate-frontier.md)
- Enables [The price of a delivery guarantee](../../causeways/rate.md)
- [Research index](../../INDEX.md)
