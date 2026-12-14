---
id: "proof-persistence"
title: "Three sharp crossings on the same three-relay graph"
state: "S7"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-polynomial", "direct-relay-hold"]
enables: ["causeway-controller", "anchor-epochs"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/PolynomialDecision.lean", "theorems": ["Routing.Polynomial.Tree.minimizes", "Routing.Polynomial.Tree.coefficient_min", "Routing.Polynomial.Tree.evaluate", "Routing.Polynomial.Tree.attain", "Routing.Polynomial.Tree.bounds", "Routing.Polynomial.Tree.positive", "Routing.Polynomial.Tree.negative", "Routing.Polynomial.Tree.exact_row", "Routing.Polynomial.Tree.decreasing", "Routing.Polynomial.Tree.single_crossing", "Routing.Polynomial.Tree.bracket", "Routing.Polynomial.strictly_decreasing", "Routing.Polynomial.left_half", "Routing.Polynomial.right_half"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/Persistence.lean", "theorems": ["ControllerExamples.Persistence.fourth_power", "ControllerExamples.Persistence.drops_decreasing", "ControllerExamples.Persistence.ratio_floor_decreasing", "ControllerExamples.Persistence.ratio_rule_decreasing", "ControllerExamples.Persistence.fraction_iff", "ControllerExamples.Persistence.negative_after", "ControllerExamples.Persistence.single_zero", "ControllerExamples.Persistence.bracket_signs", "ControllerExamples.Persistence.bracket_zero", "ControllerExamples.Persistence.drops_bracket", "ControllerExamples.Persistence.ratio_floor_bracket", "ControllerExamples.Persistence.ratio_rule_bracket", "ControllerExamples.Persistence.decimal_brackets"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/persistence.py", "command": "python scripts/experiments/persistence.py", "last_exit_code": 0}, {"path": "scripts/experiments/curves.py", "command": "python scripts/experiments/curves.py --verify-plot", "last_exit_code": 0}, {"path": "scripts/experiments/relay_hold.py", "command": "python scripts/experiments/relay_hold.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Three sharp crossings on the same three-relay graph

How predictable must the exits be for a slower, better-informed controller to win? For the [six-offer experiment](../direct/relay-hold.md) we can answer over the **whole interval** $0\le p\le1$. At each epoch the previous three-bit exit pattern is copied with probability $p$. A redraw from the stationary distribution can also repeat the same pattern, so $p$ is the copy probability. The probability the mask is unchanged is larger for $p<1$.

Both competitors pay one lost offer when they switch. A controller with all arriving telemetry may choose a path for each three-slot epoch. A local controller can act each slot using its own action history and all observed relay queue vectors. It sees no other link information. The optimization covers arbitrary mappings of these histories, even randomized choices independent of future innovations. The ratio compares expected attempts and expected deliveries, with the latter strictly positive.

## Three different questions

Let $R$ denote the held controller and $Q$ the class of queue-only rules. Write $g$ for a specific rule in $Q$ that selects a least occupied relay, stays on ties and then uses A, B, C order. Lower is better for each metric. An asterisk denotes a **separate optimum for that column**.

| Root, rounded | Difference | Sign below root | Sign above root |
|---|---|---|---|
| $\alpha=0.444643730424$ | Pooled cost of $R^*$ minus pooled cost of $g$ | Positive | Negative |
| $\beta=0.670923685785$ | Pooled cost of $R^*$ minus pooled cost of $Q^*$ | Positive | Negative |
| $\gamma=0.945912357947$ | Expected drops of $R^*$ minus expected drops of $Q^*$ | Positive | Negative |

Each row has one exact equality. For $p<\alpha$, **one simple rule $g$ beats every held policy in both metrics**. Above $\beta$ and below $\gamma$ the held class can deliver at a lower cost per packet, while the queue-only class can deliver more. For $p>\gamma$, **one fixed policy in $R$ beats every policy in $Q$ in both metrics**. At $\gamma$ it ties on drops and strictly wins on pooled cost. This last statement needs a joint witness since separate optima need not be compatible. Between $\alpha$ and $\beta$ both separate queue-only optima beat their held counterparts, but $g$ no longer wins both comparisons.

![Minimum losses and three pooled costs over mask persistence](../../persistence.svg)

[Regenerate the figure](../../scripts/experiments/curves.py) from 129 evenly spaced values and the three narrow root brackets. The segments between plotted values are visual guides. The interval proof below gives the signs.

### The queue-only optima

For every fixed queue-only policy the law of the two traffic masks is a mixture of independent draws and identical draws. The three earlier monitoring epochs are hidden and the initial route and all queues are fixed. Therefore both expected drops and attempts are affine in $p$, even with adaptive actions. Optimize the endpoints by backward induction over physical states and compatible mask pairs. At each step condition on the queue vector produced by that action.

The same rule $g$ maximizes deliveries at both endpoints. Its mean deliveries and attempts are
$$
Y_g=(4928+480p)/1024,\qquad A_g=(14192+560p)/1024.
$$
Consequently the minimum expected loss is $(38-15p)/32$ everywhere. The endpoint minima of $2A-5Y$ are zero, so every eligible rule has pooled cost at least $5/2$. Switching on the first five slots and using the last installed route on slot six attains this bound throughout. That policy loses five of six offers. Maximizing service is a different goal.

### A single held policy above the last crossing

At epoch 0 the controller has all of the mask from epoch $-3$, A and B from epoch $-2$, and A from epoch $-1$. At epoch 1 it receives C from $-2$, B from $-1$ and A from $0$. In the following table a bit equals one for a working exit. For the second route, index the eight letters from zero by the new bits in **CBA** order, with C the high bit.

| First matching condition at epoch 0 | First route | Second route for updates 000 through 111 |
|---|---|---|
| A worked at $-1$ | A | `BABABABA` |
| A or B worked at $-2$ | B | `CABACABA` |
| Any exit worked at $-3$ | C | `BABACABA` |
| Otherwise | A | `CABACABA` |

The policy is fixed across all $p$ and sees only these reports. It attains the drop optimum on $[1/2,1]$. All Bernstein coefficients of $2A-5Y$ for this policy are strictly negative on $[3/4,1]$. Since $\gamma>3/4$, the policy itself beats both queue-only minima above $\gamma$. At $p=1$ it loses $19/32$ packets and pays $357/173$ attempts per delivery.

## How the certificate works

A single history consists of masks $z,u,v,x,y$ in epochs $-3$ through $1$. Let $w$ be the integer redraw weight, either 1 or 5. Put $(m_0,\ldots,m_4)=(z,u,v,x,y)$. Each history has probability
$$
\frac{w(z)}{32^5}\prod_{k=0}^3
\big[(1-p)w(m_{k+1})+32p\,\mathbf{1}\{m_k=m_{k+1}\}\big].
$$
Use all four factors, even when mask pairs repeat. Thus each fixed-policy expectation has degree at most four. There are 64 initial transcripts, three possible first actions, eight updates and three second actions. All $4{,}608$ leaves integrate exactly over compatible histories **before** optimizing. For comparing ratios minimize $2A_R-5Y_R$ or $A_RY_g-Y_RA_g$. The latter test has degree at most five. Positive denominators make each residual test equivalent to the desired comparison, including ties.

On any subinterval, write the polynomial of each policy in the Bernstein basis $\binom{n}{i}t^i(1-t)^{n-i}$ for $0\le t\le1$. The basis is nonnegative. Optimize the second actions for each update, then the first action for each transcript. Doing this separately for each coefficient gives a lower bound, since it might use a different policy for each coefficient. One feasible policy supplies an upper bound. The [certificate generator](../../scripts/experiments/persistence.py) bisects intervals using integer arithmetic. Everywhere outside a root interval, a lower or upper bound certifies the sign. On each root interval a single feasible policy attains the lower vector and its coefficients strictly decrease. The resulting polynomial changes sign exactly once by continuity and strict decrease.

Up to positive scaling the three polynomials on their certified intervals are

| Metric | Interval | Polynomial with same sign |
|---|---|---|
| Cost versus $g$ | $[7/16,1/2]$ | $4112499-5962587p-6721773p^2-1473985p^3-70250p^4$ |
| Cost versus $Q^*$ | $[5/8,3/4]$ | $4782-4267p-3816p^2-667p^3$ |
| Drops | $[1/2,1]$ | $371631-212990p-167144p^2-25842p^3+1577p^4$ |

The signs refer to the differences in the first table. In particular the ratio residual vanishes at the same point as the ratio difference. It need not be proportional to the ratio difference.

## Scope of verification

- [PolynomialDecision.lean](../../lean/Sea/PolynomialDecision.lean) proves the two-stage optimization and Bernstein bound principles. [Persistence.lean](../../lean/Causeway/Persistence.lean) proves rational monotonicity and the exact bracketing inequalities for the named polynomials. See the [algebraic proof notes](polynomial.md).
- [relay_hold.py](../../scripts/experiments/relay_hold.py) checks the packet and observation model. [persistence.py](../../scripts/experiments/persistence.py) generates the instance coefficients, runs the policy optimizations, verifies the signs, checks the four-row rule and emits the isolating intervals. This link from the packet model to the polynomials is an **exact computational certificate outside Lean**. It uses integer or rational arithmetic, without Monte Carlo sampling or a floating-point root finder.
- Arbitrary private mixtures preserve the linear comparisons. No claim covers leaked feedback, simultaneous use of multiple paths for one offer, shared exit airtime, an adaptive sensing schedule, or changes to the loss convention. In particular setup losses are counted separately from tail drops in the packet ledger.

## Connected nodes

- Uses [Certifying a policy comparison on a whole interval](polynomial.md)
- Uses [A change in the ranking on three relay paths](../direct/relay-hold.md)
- Enables [What can an optimal controller recover from old reports?](../../causeways/controller.md)
- Enables [What survives a third relay epoch?](../../anchors/epochs.md)
- [Research index](../../INDEX.md)
