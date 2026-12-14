---
id: "proof-rate-frontier"
title: "An exact finite optimizer for a required delivery rate"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-rate-dual", "direct-held-support", "proof-queue-support", "oracle-rate", "proof-rate-special"]
enables: ["causeway-rate", "oracle-rate-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/rate_frontier.py", "command": "python scripts/experiments/rate_frontier.py", "last_exit_code": 0}]}
extension_hooks: []
---

# An exact finite optimizer for a required delivery rate

Set $\rho$ in $(0,1]$, $g=3E\rho$. The optimization is over
**all** admissible policies, including randomized policies.
A policy contributes the pair $(y,t)=(\mathbb E Y,\mathbb E T)$
of delivered packets and transmission attempts including the final
recovery. Infeasible means no policy has $y\ge g$. Otherwise
minimize $t/y$ over that constraint.

[Run the calculator](../../scripts/experiments/rate_frontier.py)
from the research directory.

```sh
python3 scripts/experiments/rate_frontier.py --epochs 2 --copy 1/2 --floor 1/2
python3 scripts/experiments/rate_frontier.py --epochs 3 --copy 23/24 --floor 3/4
```

It prints exact rational counts, the maximum feasible expectation,
the minimum ratio, and one or two deterministic programs with their
probabilities. The program keys are `price` and `side`. Draw once
before traffic. Pass those keys and the original horizon and copy
probability to [queue support](queue-support.md) or
[held support](../direct/held-support.md) to replay a program on its
own observations. The two implementations label lanes A, B, C by
4, 2, 1. The [independent short tree](../oracles/rate.md) uses
1, 2, 4. Use `--policy held` for only the held class on larger runs.
The number of queue posteriors can grow exponentially.

On the first example the queue policy mixes at price $7449/2575$.
The smaller and larger delivery programs have means $5/2$ and
$5135/1024$. To reach exactly 3, choose the latter with probability
$512/2575$. At a target of 4 the same two programs suffice but the
probability is $1536/2575$. The price per delivery consequently
rises from $335117/123600$ to $454301/164800$. The held price
$1506145/550902$ falls strictly between them.

## Why the algorithm terminates with the optimum

This argument works for **any** finite observation and action tree
with nonnegative payments. Fixing all private random bits produces
a deterministic tree. Thus the set of attainable pairs is the
convex hull of a finite set. A linear objective takes its minimum
at a deterministic point. At any price $\theta$, ask for the
smallest and largest $y$ minimizing $t-\theta y$. These endpoints
and the rightmost lowest point can be returned by the two dynamic
programs. No enumeration of randomization weights is needed.

1. Start at the largest $y$, breaking ties by least $t$. If this
   misses the floor, report infeasibility. Otherwise set
   $\theta=t/y$ and ask for the large endpoint. A negative
   minimum gives a strictly smaller ratio with positive denominator.
   Repeat. This strictly descends through a finite set of ratios.
   At zero minimum the large endpoint maximizes $y$ among minimum
   ratio points. If feasible, return it.
2. Otherwise keep that point on the left of $g$ and the delivery
   maximum on the right. Ask for both endpoints at the price equal
   to the slope of the chord between them. If the exposed face
   straddles $g$, interpolate. If it lies strictly on one side,
   replace the bracket point on that side by the nearer endpoint.

The latter step terminates too. The lower boundary is a convex
piecewise linear graph on the interval of feasible delivery counts.
A chord slope has a supporting contact within its horizontal range.
If either bracket point itself minimizes the priced objective,
both do and the whole chord is exposed. Otherwise every contact
is strictly inside the bracket. Thus every replacement removes
at least one vertex, and the price cannot be less than the slope
of the initial supporting ray.

Finally write $R$ for the ratio attained. In the binding case the
supporting line at price $\theta$ passes through $(g,Rg)$ and lies
below $(0,0)$ even if zero is unattainable. Indeed its value at
the minimum-ratio point is at most the height of that point and
its slope is at least the minimum ratio. Thus $\theta\ge R$.
In the slack case choose $\theta=R$. In both cases every admissible
policy satisfies
$$
 t-Ry\ \ge\ (\theta-R)(y-g).
$$
This is the [dual certificate](../sea/rate-dual.md). The program
prints $\theta-R$ as `excess_price`. The default checks compare
108 floor calculations, including 20 nontrivial coins, and both
ends of 335 exposed edges against separately enumerated hulls.
The [packet proof](rate-special.md) verifies the startup examples
in Lean. The general finite algorithm and its termination argument
are supplied here.

## Connected nodes

- Uses [One supporting line certifies a delivery floor](../sea/rate-dual.md)
- Uses [How much an extra held delivery costs](../direct/held-support.md)
- Uses [How to price queue histories using the full mask posterior](queue-support.md)
- Uses [Raising the delivery floor can reverse the cost ranking](../oracles/rate.md)
- Uses [From packet transitions to two optimal private coins](rate-special.md)
- Enables [The price of a delivery guarantee](../../causeways/rate.md)
- Enables [Replaying the delivery-floor and graph results](../oracles/rate-audit.md)
- [Research index](../../INDEX.md)
