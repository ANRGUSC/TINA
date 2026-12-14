---
id: "proof-ack"
title: "Three sharp limits on optimal service with a finite buffer"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-forecast", "proof-commitment"]
enables: ["oracle-burst", "proof-control", "proof-locked", "proof-delegation"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Forecast.lean", "theorems": ["Forecast.horizon_floor", "Forecast.horizon_exact", "Forecast.observation_floor", "Forecast.lottery_exact"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/ForecastExtra.lean", "theorems": ["Forecast.universal_formula", "Forecast.optimal_horizon", "Forecast.lottery_drops", "Forecast.lottery_pooled"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/StrictForecast.lean", "theorems": ["Forecast.bellman_lower", "Forecast.drops_value", "Forecast.drops_boundary", "Forecast.profile_strict_iff", "Forecast.profile_pooled_iff"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/SwitchBudget.lean", "theorems": ["Forecast.flips_strict", "Forecast.calendar_drops_iff", "Forecast.calendar_pooled_iff", "Forecast.budget_drops_iff", "Forecast.budget_pooled_iff"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Three sharp limits on optimal service with a finite buffer

A transmitter chooses one of two complementary outgoing links before each service. It knows the initially working link. At each slot the working link stays with probability $s/(s+f)$ and flips with probability $f/(s+f)$, independently of the previous innovations. Only that link works. With a known attempted link, a reliable success or failure bit identifies the working link exactly. The local ACK rule uses that identity next.

## How much can any predictor recover?

Let $d$ be the number of unseen innovations between the last usable observation and service. Give the controller the *entire* truth through that observation. Any collection of timestamped reports, route computations, private memory and side signals is covered if its joint value agrees across continuations of that prefix, after fixing independent randomness. This condition includes report timing and silence. For a lower bound the controller may actually know less. Attainment requires recovering the observed identity and being able to act on it.

On every prefix, odd and even flip masses start at $(0,1)$ and evolve by $(o,e)\mapsto(so+fe,se+fo)$. Their sum is $(s+f)^d$. Their absolute difference is $|s-f|^d$. Therefore

$$r_d=\frac{1}{2}\left(1-\left|\frac{s-f}{s+f}\right|^d\right).$$

Here $r_0=0$. Use the last identity, reversing it for odd $d$ if $f>s$. Choosing the other identity adds $|s-f|^d/(s+f)^d$ to risk. Idling forfeits the whole opportunity. At $s=3,f=1$, optimal risk is $(1-2^{-d})/2$. A newer correlated proxy recovering the identity at a smaller age strictly improves this bound for $0<f<s$.

[Forecast.lean](../../lean/Sea/Forecast.lean) derives the losses on actual history trees. See `binary_losses`, `horizon_exact`, `mixed_sealed`, `observation_floor`, `proxy_strict` and `lottery_exact`. [ForecastExtra.lean](../../lean/Sea/ForecastExtra.lean) proves `optimal_horizon` for either sign of correlation. Each slot can be evaluated on the same full tree. No independence between different slots' errors is needed.

## Sharp thresholds for a finite queue

Assume $0<f<s$. The queue holds $K=k+1$ packets and starts empty. One packet arrives before each of $T=n+1$ services. A full queue rejects the arrival. Afterward all residents drain reliably. Count every attempt including drain. Only the first $T-1$ services affect drops. Pooled cost equals total attempts divided by total deliveries.

Each cell below is **necessary and sufficient** for the local ACK rule to beat every policy in that row. The restrictions in the rows are tested separately. All policies can see at most the pre-service history. Cost comparisons require one attempt in every slot.

| Restriction | Strictly fewer expected drops | Strictly lower pooled cost |
|---|---|---|
| Extra report lag beyond one slot | $T\ge K+2$ and some age $\ge2$ in slots $2,\ldots,T-1$ | Some age $\ge2$ in slots $2,\ldots,T$ |
| Fixed calendar requiring a command to repeat | $T\ge K+1$ and some repeat in slots $2,\ldots,T-1$ | Some repeat in slots $2,\ldots,T$ |
| At most $B$ route changes on every path | $T\ge K+1$ and $B<T-2$ among the first $T-1$ actions | $B<T-1$ among all $T$ actions |

For the information row, admissible policies may use the full prefix through each cutoff. A mandatory repeat in slot $j$ copies the action in $j-1$. Switching counts exclude the initial choice. The drop bounds also allow idle commands, counting a transition to or from idle as a change.

**Why the thresholds differ.** The ACK rule minimizes every nondecreasing penalty on misses by assigning the more likely outcome to the cheaper continuation. A wrong action strictly increases the expected overflow penalty if all remaining misses could still cause overflow. A hidden previous bit forces a wrong action in one of two sibling histories, possibly after one hit. A required repeat forces a deviation on the all-flips path itself, where every earlier ACK action missed. That saves one slot in the strict threshold. At $T=K+1$, an open-loop alternating sequence matches the ACK drop risk $(f/(s+f))^K$. This tie requires freedom to change routes.

[StrictForecast.lean](../../lean/Sea/StrictForecast.lean) proves `bellman_lower`, `drops_value`, `drops_boundary`, `profile_strict_iff` and `profile_pooled_iff`. [SwitchBudget.lean](../../lean/Sea/SwitchBudget.lean) proves `flips_strict`, `calendar_drops_iff`, `calendar_pooled_iff`, `budget_drops_iff` and `budget_pooled_iff`. The namespace is `Forecast`. With independent finite seeds, average the drop masses and sum the cross-multiplied cost inequalities. See `lottery_drops` and `lottery_pooled` for the hidden-bit case.

## Connected nodes

- Uses [Prediction at the age of actual use](../sea/forecast.md)
- Uses [What mean errors imply about loss, attempts and waiting](commitment.md)
- Enables [Independent replay of optimal delayed service](../oracles/burst.md)
- Enables [When a control graph forces a strict queue penalty](control.md)
- Enables [Exactly when delays and fixed updates force a loss](locked.md)
- Enables [What can one installed program do with an ACK?](programs-feedback.md)
- [Research index](../../INDEX.md)
