---
id: "anchor-spare"
title: "When does a first-slot wait save attempts?"
state: "S0"
track: "anchor"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-matching-queue", "proof-joint-graph"]
enables: ["proof-spare-circuits", "sea-spare-drift", "proof-spare-count", "oracle-spare", "proof-spare-demo", "proof-spare-corr", "causeway-spare"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "anchors/scripts/spare_anchors.py", "command": "python anchors/scripts/spare_anchors.py", "last_exit_code": 0}]}
extension_hooks: []
---

# When does a first-slot wait save attempts?

With two sources, three independent fair exits and free route changes,
waiting in the first slot ties a mixture of fixed routing and full
search at nine slots and saves **$1/224$ attempt per slot at ten**.
These tests compare specific policies. Optimality remains a separate
question.

Each source may send one packet or wait each slot. The senders must
choose distinct neighboring relays. Each first hop costs one attempt,
even if a full relay rejects it. Every occupied relay then tries its
exit once, including newly filled relays. Failed packets stay in place.
A terminal resident drains in one more attempt. The sender sees
pre-offer queues and remembers past actions.

In tests 1–4 each exit independently works with probability $1/2$ on
each draw. The live set is drawn initially, then redrawn with probability
$r$ each epoch and otherwise copied. An epoch has
$b\ge2$ slots. Take $r\to0$ and $Er\to\infty$ for $E$ epochs at fixed
$b$. Write $y,t$ for expected deliveries and attempts per slot across
both sources, and $f=t-2y$.

## 1. Which pairs can work together?

Write $AB/BC$ for neighborhoods $\{A,B\}$ and $\{B,C\}$. Sending to
vacant members of the fixed pair $AB$ gives $(y,t)=(1,3)$ on all three
graphs below. Each live member delivers at cost two and each blocked
member retries once per settled slot.

| Neighborhoods | Mean maximum live matching | Live set $BC$ |
|---|---:|---:|
| $ABC/ABC$ | $11/8$ | 2 |
| $AB/BC$ | $11/8$ | 2 |
| $A/BC$ | $5/4$ | 1 |

The first two graphs can match any pair, so the eight masks give
$(0+3+6+2)/8$. The last graph gives $1/2+3/4$. It has the same maximum
matching size on the full graph, yet counting live labels overstates
service on $BC$. Tests 2–4 use the first two graphs.

## 2. Fresh draws and copies without redraw flags

Start with pair $AB$. With no resident, send on the remembered pair.
Otherwise send to every vacant relay. **Full search** always does this.
**Waiting** makes one exception each epoch. If the first slot starts
with one resident, send only to the alphabetically first vacancy.
After any slot that leaves all queues empty, remember the first two
tested labels in alphabetical order. Residents count as tests.

Let $q$ count residents. On a fresh draw, testing two labels stops
the search if both work. Any failure makes the next slot test all
three labels. When all three are tested initially, all failures
are already known. The settled counts have the following frequencies.

| First tests | $q'=0$ | $q'=1$ | $q'=2$ | $q'=3$ |
|---|---:|---:|---:|---:|
| Two | 2/8 | 2/8 | 3/8 | 1/8 |
| Three | 1/8 | 3/8 | 3/8 | 1/8 |

Full search uses the first row only from $q=0$. Waiting uses it from
$q=0,1$. The stationary mass on those starting states solves
$w=(2w+1-w)/8$ for full search and $w=4/8$ for waiting. Mixing the
rows with these weights gives the two stationary laws below.

| Policy | Probabilities for $q=0,1,2,3$ | $y$ | $f$ |
|---|---|---:|---:|
| Full search | $(1/7,5/14,3/8,1/8)$ | $11/8$ | $83/56$ |
| Waiting | $(3/16,5/16,3/8,1/8)$ | $11/8-5/(16b)$ | $23/16$ |

Copies preserve the settled state. They cost $q$ failures per slot
and deliver $\min(2,3-q)$ per slot, less one delivery per waiting epoch
at $q=1$. The fresh transition matrix has positive entries, so mixing
it with the identity at redraw probability $r$ gives the same stationary
law and a transient contribution of order $1/(Er)$. Initial and redraw
epochs occupy an expected fraction at most $1/E+r$. Their bounded
rewards and the final drain do not affect the limits.

## 3. The change between nine and ten slots

Randomize once between the fixed pair and full search. Interpolating
attempts and deliveries gives $t_{\rm line}(y)=3y+2(y-1)/7$.
At the waiting policy's own rate, subtract its attempts from the line.

$$
t_{\rm line}(y_{\rm wait})-t_{\rm wait}
=\frac{5(b-9)}{112b}.
$$

| $b$ | $y_{\rm wait}$ | Attempts saved per slot |
|---:|---:|---:|
| 8 | $171/128$ | $-5/896$ |
| 9 | $193/144$ | $0$ |
| 10 | $43/32$ | $1/224$ |

At $y=5/4$, full search with probability $2/3$ and the fixed pair
otherwise costs $107/35$ attempts per delivery. At ten slots, use
waiting with probability $8/11$ and the fixed pair otherwise to get
$168/55$, saving $1/385$ per delivery at that same rate.

## 4. Forgetting a recovered resident

Start with a packet at $C$ and live set $AC$. Waiting sends to $A$,
and both attempts to exit succeed. The queues are empty. Remembering
$AC$ gives two deliveries next slot. Resetting to $AB$ gives one and
leaves a failed resident at $B$. A count sufficient for the transition
table can lose information needed to implement the policy.

## 5. A common bit breaks the independent calculation

Take just two slots on $ABC/ABC$ starting empty. Send to $A$ first.
If it clears, send to $AB$ next. Otherwise both sources wait. Drain
the $R$ remaining residents and include recovery in delivery and
attempt totals $Y,T$. No tested live label is skipped and no first
hop is rejected, so independent fair exits predict zero residual.

| Fair law | $\mathbb E Y$ | $\mathbb E T$ | $\mathbb E R$ | $\mathbb E(T-3Y+R)$ |
|---|---:|---:|---:|---:|
| Eight equally likely masks | 2 | $21/4$ | $3/4$ | 0 |
| All live or all blocked, equally likely | 2 | 5 | $1/2$ | $-1/2$ |

With a common bit, seeing $A$ clear guarantees that $B$ works. This
finite check isolates the independence assumption in the ledger.

## Replay

From the routing directory run [the packet replay](scripts/spare_anchors.py)
with `python3 anchors/scripts/spare_anchors.py`. It checks matchable relay
sets, every labeled starting state of the two rules and every fresh
mask followed by a copy for $b=8,9,10$. It prints exact JSON and raises
an error on a mismatch.

## Connected nodes

- Uses [Exactly which source rates cost three attempts on a graph?](../nodes/proofs/matching-queue.md)
- Uses [One spare relay gives simultaneous improvements at large report ages](../nodes/proofs/joint-graph.md)
- Enables [One spare on a graph](../nodes/proofs/spare-circuits.md)
- Enables [A finite price certificate for hidden redraws](../nodes/sea/spare-drift.md)
- Enables [What a relay test costs when only one label can be spared](../nodes/proofs/spare-count.md)
- Enables [A hidden redraw changes the first corner of the one-spare boundary](../nodes/oracles/spare.md)
- Enables [Two sources at five quarters, with the flag after slot one](../nodes/proofs/spare-demo.md)
- Enables [When do fair but correlated exits cost less than three attempts?](../nodes/proofs/spare-corr.md)
- Enables [Why the best use of a spare relay changes at ten slots](../causeways/spare.md)
- [Research index](../INDEX.md)
