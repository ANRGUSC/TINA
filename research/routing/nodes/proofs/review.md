---
id: "proof-review"
title: "Which future reviews change the decision now?"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-reconfigure", "proof-control"]
enables: ["oracle-calendar", "direct-review", "causeway-controller"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Review.lean", "theorems": ["Review.lower", "Review.attain", "Review.value_gap", "Review.recursion", "Review.switch_iff", "Review.stay_iff", "Review.switch_cuts", "Review.calendar_switch", "Review.calendar_stay", "Review.partition_invariance", "Review.periodic_switch", "Review.stay_forever", "Review.eventually_switch", "Review.five_minutes", "Review.frequency_value", "Review.fresher_next"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/ReviewLink.lean", "theorems": ["Review.physical_transition", "Review.physical_gain", "Review.physical_price", "Review.physical_charge"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Which future reviews change the decision now?

With five minutes left, a controller can rationally pay for a route change that would cost more than it saves over the next minute alone. **At constant report age, the optimal first switching decision depends on the remaining service time, even if the next review is much sooner.** More frequent reviews can still lower the total cost. When a fresher report is due soon, waiting can become strictly optimal.

## Decisions over a sequence of holds

Use the [two-port model](reconfigure.md) over $N$ consecutive holds. At review $i$, the controller sees a sign $Y_i$ and knows the installed route. Choosing the other route incurs a fixed charge $c$ in missed-service equivalents. The selected route remains installed for all $L_i$ slots and carries over to the next review. Minimize expected misses plus all switching charges, with zero terminal cost.

Suppose the sign has symmetric stay and flip weights $s,f$, with $0\le f\le s$ and $s+f>0$. Write $\rho=(s-f)/(s+f)$. At time $t_i$ the newest observed timestamp is $z_i=t_i-d_i$. Timestamps are nondecreasing and fixed in advance. Conditional on the full available history, the extra expected misses from using the opposite of $Y_i$ are

$$B_i=\sum_{j=0}^{L_i-1}\rho^{d_i+j}.$$

The next observed sign differs with probability $(1-a_i)/2$, where $a_i=\rho^{z_{i+1}-z_i}$. The last transition is irrelevant. These conditional laws require a sufficient report and exogenous evolution. The policy can use the entire history. Current misses may be correlated with the next sign because only the expectation of an additive cost is needed.

Let $V_i(0)$ and $V_i(1)$ denote minimum remaining cost on agreement and disagreement. Put $\Delta_i=V_i(1)-V_i(0)$ and $\Delta_{N+1}=0$. Backward induction gives

$$
H_i=B_i+a_i\Delta_{i+1},\qquad
\Delta_i=\min(c,H_i),\qquad
V_i(0)=\frac{L_i-B_i}{2}+V_{i+1}(0)+\frac{1-a_i}{2}\Delta_{i+1}.
$$

Choosing against the sign raises the chance of disagreement at the next review by $a_i$. This adds $a_i\Delta_{i+1}$ to the current disadvantage $B_i$. On agreement, stay. Both actions tie there only if $c=H_i=0$. On disagreement, **switch when $c<H_i$, stay when $c>H_i$, and allow either at equality**. The smaller of the two costs above the aligned value is exactly $\Delta_i$.

## Which future reports can change today's decision?

Put $T_m=L_1+\cdots+L_m$ and $G(T)=\rho^{d_1}\sum_{j=0}^{T-1}\rho^j$. On disagreement at the first review, switching is optimal exactly when **all** the following comparisons hold.

$$
c\le G(T_N),\qquad
c(1-\rho^{z_{m+1}-z_1})\le G(T_m)\quad(1\le m<N).
$$

Expand the nested minima in $H_1$. Each proper prefix contributes its cumulative benefit plus $c$ times the product of its transition factors. The terminal prefix has no further charge. In each sum the term for slot $j$ of hold $i$ is $\rho^{z_i-z_1}\rho^{d_i+j}=\rho^{d_1+T_{i-1}+j}$, with $T_0=0$. This accounts for the age at actual service.

**Constant age.** Now $z_{m+1}-z_1=T_m$, so every proper-prefix comparison follows from the terminal one. For any partition into positive holds, switching is optimal iff $c\le G(T_N)$ and staying is optimal iff $G(T_N)\le c$. For $N$ equal holds of length $L$, this threshold is $B_1\sum_{j=0}^{N-1}(\rho^L)^j$. With $0\le\rho<1$ it equals

$$
G(T_N)=\frac{\rho^{d_1}(1-\rho^{T_N})}{1-\rho}.
$$

At or above $\rho^{d_1}/(1-\rho)$, staying remains optimal for every finite horizon. Below it, every sufficiently long horizon forces switching on disagreement, uniformly over review times. If $\rho=1$ the threshold is simply $T_N$. With $\rho=0$ use $0^0=1$.

## Two examples

- **Review frequency.** The sign flips with probability $1/10$ each minute. The report age is two minutes and a change costs one missed service. At disagreement the one-minute benefit is $0.64$, while the five-minute benefit is $2.151424$. With five minutes left both one long hold and five one-minute reviews switch now. Optimal expected cost falls from $2.424288$ to $2.264$ with the extra reviews.
- **A fresher report next time.** Take two single-slot holds, a flip probability of $1/4$, initial age two and price $7/20$. With ages $(2,2)$ the switching threshold is $3/8$, so change now. With ages $(2,1)$ the second timestamp advances by two. The next gap is $7/20$ and the current comparison is $1/4+(1/4)(7/20)=27/80<7/20$. Wait. The terminal test alone misses this reversal.

## Proof boundary

[Review.lean](../../lean/Sea/Review.lean) formalizes the conditional-cost process in namespace `Review`. Its contingent plans allow separate continuations after every observed history. `lower` and `attain` prove optimality. `switch_iff`, `stay_iff` and `switch_cuts` prove the general comparisons for arbitrary stage data. The substitution of timestamp ages in the prefix test above uses the separate [one-hold calculation](../../lean/Sea/Reconfigure.lean). The constant-age specialization, `calendar_switch`, `calendar_stay`, `partition_invariance`, `stay_forever` and `eventually_switch`, uses exact integers with $\rho=r/u$ and $c=C/Q$. Divide the value by its transition mass and $Qu^d$ for missed-service equivalents. `five_minutes`, `frequency_value` and `fresher_next` check the examples.

If switching instead disables service temporarily, lost opportunities depend on which transmissions would have succeeded. That model requires its own cost calculation. Buffer overflow, deadlines, adaptive measurement schedules and information revealed by the chosen route can also change the recursion.

[ReviewLink.lean](../../lean/Sea/ReviewLink.lean) connects the constant-age stages to the physical forecast. `Review.physical_transition` identifies the next report's transition masses, `physical_price` identifies both miss terms and `physical_charge` proves equality to the full one-hold tree cost after clearing denominators. `Review.switch_cuts` proves the general stage comparison. The displayed varying-age version substitutes the timestamp law by the telescoping calculation above.

## Connected nodes

- Uses [Is it worth changing routes for a single hold?](reconfigure.md)
- Uses [When a control graph forces a strict queue penalty](control.md)
- Enables [Independent checks of holds, charges and forecast reversals](../oracles/calendar.md)
- Enables [Calculate optimal switching with several reporting clocks](../direct/review.md)
- Enables [What can an optimal controller recover from old reports?](../../causeways/controller.md)
- [Research index](../../INDEX.md)
