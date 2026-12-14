---
id: "friction-rate"
title: "Can one lost admission pay for a skipped test?"
state: "S5"
track: "hybrid"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-price-probe", "sea-rate-dual"]
enables: ["hybrid-pair-price"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/price_oracle.py", "command": "python scripts/experiments/price_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Can one lost admission pay for a skipped test?

**One lost admission can be too cheap.** In an epoch of three
offers, changing the route before the first test can reduce the
number of residents left retrying after a redraw. The savings persist
for many epochs. A comparison that ends as soon as the sender sees
another working relay can miss the cost of this choice.

## Incidental friction and the revision from three to two

A count of full relays conflates two situations. With one full relay
and a known working exit the sender can serve at once if installed
there. After just one failure and no success the next new test can
add another resident. Retain the count and split on whether a
successful test has occurred since the last draw. This extra bit
belongs to the analysis. The sender never gets a redraw flag.
The [conditional averages](../sea/price-probe.md) then account for
a sequence of failed probes and for simultaneous tests separately.
This uses one revision, leaving $B=2$.

## Essential friction at a live relay

Minimize expected attempts minus $(2+\lambda)$ times expected
deliveries. Time is measured in units of redraw probability $r$ per
epoch, so each admission lost costs $r\lambda/3$ on the potential
scale. Suppose exit A is blocked and B and C work. Starting on A,
commands ABB then CCC leave A full and both other exits tested.
On a copy, switching to B then staying twice costs just one admission.
On a redraw, the first slot tests only A. Staying on C would test
both A and C.

Writing $X=v_1-v_0$ and $Z=v_2-v_1$, the difference of these fresh
continuations is $D_1=10X/32$. An immediate charge would require
$\lambda\ge3D_1$. The same shortfall appears whether one enumerates
the two tested sets with their labels or uses the averaged rows.
At the limiting gaps $(X,Z)=(16/11,216/121)$ the relevant price is
$2297/1815$ and $3D_1=15/11$. The shortfall is $178/1815$.

This also fails at finite scaled time. At $t=8$,
$X=(16/11)(1-e^{-11/2})$. The first four terms of the exponential
series give $e^{11/2}>32$. Even the limiting price leaves a shortfall
greater than $3221/58080$. The [exact check](../../scripts/experiments/price_oracle.py)
reproduces these numbers and the 54 queue comparisons for all lane
permutations, installed routes and commands.

## Route to S6

Freeze the conditional averages. The remaining constraint is that the
sender must use the same actions on indistinguishable histories. A
fresh mask with only B working has weight $5/32$ and mimics the copy
until C is tried again. At that test it forces a second resident.
[Pair the two histories](../hybrid/pair-price.md), count how often
there can be no return, and bound the change of the price over the
delay. The failed inequality rules out an immediate charge alone.
It leaves the optimality of the proposed schedule to this comparison.

## Connected nodes

- Uses [What the next queue test does to a price bound](../sea/price-probe.md)
- Uses [One supporting line certifies a delivery floor](../sea/rate-dual.md)
- Enables [Charging a skipped test at the next return](../hybrid/pair-price.md)
- [Research index](../../INDEX.md)
