---
id: "friction-return-completion"
title: "Every costless test set can be extended to a basis at no loss"
state: "S5"
track: "hybrid"
status: "refuted"
branch_budget_remaining: 1
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["friction-multi-basis", "proof-multi-graph", "oracle-return"]
enables: ["proof-return-unequal", "causeway-return"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/return_completion.py", "command": "python scripts/experiments/return_completion.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Every costless test set can be extended to a basis at no loss

**Refuted claim.** Suppose testing a fixed matchable set on a fresh
mask preserves the expected value of the [finite recursion](../proofs/multi-graph.md).
If it has less than full rank, some fixed extra label raising its rank
also preserves the value.

Use seven source neighborhoods
$$
 AB,\quad CD,\quad ACE,\quad FG,\quad HI,\quad FHJ,\quad EJ.
$$
These are two copies of the [five-label graph](multi-basis.md) with
one source joining them. Draw ten independent fair bits on the same
clock. Take two slots, slope $\lambda=2$ and two rounds starting from
zero. The calculation applies with or without a redraw flag after
opening.

The six labels $T=ACEFHJ$ can all be matched on the first six sources.
Each of $B,D,G,I$ extends $T$ to a basis. To add $B$, assign the seven
sources in order to $B,C,A,F,H,J,E$. Swapping the first two relay
pairs and exchanging the two copies give the other extensions.
All four labels therefore lie outside the closure of $T$.

Let $V_n$ be the value with $n$ holds left. Write $W_n(S)$ for the
mean of $V_n$ just after marking all fresh outcomes on $S$. The
[exact calculation](../../scripts/experiments/return_completion.py) gives
$$
 W_2(\varnothing)=W_2(T)=\frac{4985525}{524288},\qquad
 W_2(T)-W_2(T\cup\{i\})=\frac3{8192}
 \quad(i=B,D,G,I).
$$

## Why the seventh choice needs the outcomes

Each fixed extra test loses on exactly one of the 64 equally likely
outcomes on $T$. All other outcomes on $T$ make that probe tight.

| Extra test | Sole failed label in the exceptional outcome | Conditional loss |
|---|---|---:|
| $B$ | $C$ | $3/128$ |
| $D$ | $A$ | $3/128$ |
| $G$ | $H$ | $3/128$ |
| $I$ | $F$ | $3/128$ |

Choosing the seventh label **after** seeing the first six outcomes
always permits a tight probe. For example, use $B$ unless $C$ alone
failed, then use $D$. A fixed extension must be chosen before those
results arrive. Rank measures feasibility and leaves this information
cost undetermined. The calculation concerns finite values and gives
no separation between a limiting queue score and a program bound.

## Reproducing the enumeration

Use $R$ for matching rank, $X$ for a fresh live set and $(F,L)$ for
failed and working marks. In round one
$$
 V_1(F,L)=R(L)-|F|+
 \mathbb E[R(X)\mid X\supseteq L,\ X\cap F=\varnothing].
$$
Indeed a hold is bounded by $2R(L)-|F|$. Testing a new label outside
the closure of $L$ preserves the displayed mean, since its expected rank
increment and expected failure both equal $1/2$. Any other test can
only lower the mean. Once no such label remains the live rank is known,
so the bound is attained by holding. In particular
$$
 W_1(S)=W_1(\varnothing)-
   \mathbb E[|S\cap X|-R(S\cap X)] .
$$
Each further label decreases $W_1$ by at most $1/2$.

With a flag, the best hold value in round $n=1,2$ is
$$
 \max_{O\subseteq L,\ R(O)=|O|}
 \left(|O|+R(L)-|F|+W_{n-1}(F\cup O)\right).
$$
Extending a nonmaximal opener by one working label earns one and costs
at most $1/2$ in fresh mean. Thus a basis opener attains the maximum.
Repeating it in slot two requires no additional observations after
agreement. The same hold works with hidden redraws. Conversely later
forced tests cannot raise expected continuation by the probe inequalities.

Compare each hold maximum with every available single-probe mean at
the same round, visiting larger marked sets first. The script uses
integer units of $2^{-20}$ and checks divisibility before each average.
It evaluates 118,098 states over the two rounds, 2,079,000 opening
choices and 393,660 single probes, then checks the 256 conditional
comparisons in the table.

## Connected nodes

- Uses [Every matchable first probe is tight](multi-basis.md)
- Uses [An exact certificate for hidden changes on a matching graph](../proofs/multi-graph.md)
- Uses [When a failed resident is worth more than a working relay](../oracles/return.md)
- Enables [An exact price criterion with unequal exit probabilities](../proofs/return-unequal.md)
- Enables [Can an unchanged queue hide a reason to switch relays?](../../causeways/return.md)
- [Research index](../../INDEX.md)
