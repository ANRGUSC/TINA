---
id: "hybrid-pair-price"
title: "Charging a skipped test at the next return"
state: "S6"
track: "hybrid"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["friction-rate", "sea-price-probe", "sea-three"]
enables: ["proof-queue-rate", "oracle-rate-audit"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Hybrid/PairPrice.lean", "theorems": ["Routing.PairPrice.gap_bounds", "Routing.PairPrice.coverage", "Routing.PairPrice.signs", "Routing.PairPrice.waiting", "Routing.PairPrice.one_miss_short", "Routing.PairPrice.singleton", "Routing.PairPrice.one_step", "Routing.PairPrice.same_history", "Routing.PairPrice.deadline", "Routing.PairPrice.span"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["H60"]
---

# Charging a skipped test at the next return

An isolated first-slot miss can save more in future retries than it
costs in deliveries. On the [three-relay law](../sea/three.md),
one particular hidden redraw covers the difference. The argument
uses the fact that the sender sees queues and its own commands only.

## Follow the abandoned lane

Fix the seed. Work on a sequence of copy epochs with unchanged tested
lanes, at least one tested success and $k$ residents. A first-slot
miss with a missed admission on either adjacent slot costs two
admissions. Count the preceding third slot and the following second
slot as candidates for this charge. These pairs of candidates are
disjoint across epoch boundaries. Set the first epoch of the sequence
aside if the preceding slot is unavailable.

Suppose instead that **both neighbors admitted**. The sender used a
live $i$, switched to $j$ and then used a live $j$. With two residents
this is impossible. With one resident the mask is exactly $\{i,j\}$.
Mark the first slot $b$ of the switch. Let $d_b$ be the first later
slot testing $i$ before the next draw, or the exclusive segment end
if none does.

Change just the flag at $b$ to a redraw and draw $\{j\}$. Leave all
other draws and flags fixed. Until $d_b$, service sees the blocked
resident and possibly $j$ on both paths. All queue vectors and
commands agree by induction, even if the sender changes routes many
times. The admission at $b+1$ establishes a working lane on the new
path. A return at $d_b$ now leaves **two** residents in place of one.
For each charged test the most recent redraw identifies $b$ uniquely.
Replacing it by a copy reconstructs the source path. This gives
weight ratio $5r/(32(1-r))$ for $0<r<1$, using paths that specify a
fresh mask only at draws. The same test cannot be used twice.

For any later mark $a$ in the segment, one of $a-1,a+1$ must test
$i$. Thus $d_b\le a+1$, and only the last mark can lack a return.
Summing these inequalities for consecutive marks bounds
$\sum_b(d_b-b)$ by the segment length plus the number of marks.
If the gap at the return changes by at most $K r(d_b-b)$ from its
value at $b$, using the earlier value costs $O(r^2 H)$ after weighting
for $H$ slots as $r\to0$. Unmatched marks cost $O(r)$ each on this
same potential scale.

## What the return pays

Use the [price differences](../sea/price-probe.md) $X=v_1-v_0$,
$Z=v_2-v_1$, $32D_1=10X$, $32D_2=5X+10Z$. Assume
$$
 0\le X\le16/11,\quad X\le Z\le27X/22,\quad
 31\lambda\ge23+16D_1+6D_2,\quad
 15\lambda\ge7+16D_1+6D_2 .
$$
Then $D_1\le5/11$ and $3D_1/2\le D_2\le19D_1/11$.
In particular $12D_2-16D_1\le4$ and $33D_2-32D_1\le14$.
The first inequality gives $5\lambda\ge1+6D_2$, which pays for
waiting after two failures. The second gives $2\lambda\ge3D_2$.
For a single miss and a return, $D_1-5Z/32\le5/22<23/93\le\lambda/3$.
Thus the two allowances are
$$
 2\lambda/3\ge D_k\quad(k=1,2),\qquad
 \lambda/3+5Z/32\ge D_1 .
$$

## Verification

[PairPrice.lean](../../lean/Hybrid/PairPrice.lean) proves the bounds
on a common integer scale in `gap_bounds`, `coverage`, `signs` and
`waiting`. Theorem `one_miss_short` checks the stationary shortfall.
Theorems `singleton`, `one_step` and `same_history` use the actual
packet update and arbitrary history policies up to the first return.
Theorems `deadline` and `span` prove the delay bounds for marked
slots satisfying the stated spacing and service conditions.
The weight comparison and the passage to the
[limiting optimum](../proofs/queue-rate.md) are mathematical arguments
in prose. The [rational check](../../scripts/experiments/price_oracle.py)
also tests all vertices of the gap triangle split at the line where
the two lower bounds on the price agree. The residuals at the least
permitted price are affine on each part and increase with the price.

## Connected nodes

- Uses [Can one lost admission pay for a skipped test?](../friction/rate.md)
- Uses [What the next queue test does to a price bound](../sea/price-probe.md)
- Uses [How much a held controller loses when a mask is redrawn](../sea/three.md)
- Enables [The optimal queue sender has three operating regimes](../proofs/queue-rate.md)
- Enables [Replaying the delivery-floor and graph results](../oracles/rate-audit.md)
- [Research index](../../INDEX.md)
