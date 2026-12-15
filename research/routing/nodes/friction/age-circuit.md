---
id: "friction-age-circuit"
title: "The circuit test suffices for every deletion-closed family"
state: "S3"
track: "oracle"
status: "refuted"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-multi-mixed"]
enables: ["causeway-age"]
refuted_by: ["oracle-age-census"]
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_census.py", "command": "python scripts/experiments/age_census.py", "last_exit_code": 0}]}
extension_hooks: []
---

# The circuit test suffices for every deletion-closed family

Link $a$ conflicts with each of $b_1,b_2$. The two leaves can transmit together. The maximal actions are $\{a\}$ and $\{b_1,b_2\}$. Both circuits contain the centre and one leaf. With the centre current and the leaves stale, no circuit contains two stale links. Yet the controller needs to distinguish two completions when $a$ works. With both leaves dead only the centre wins. With both live only the leaves win. This refutes the extension of the [matroid converse](../proofs/multi-mixed.md) to all deletion-closed families.

## The conditional gain

Condition on the available information, including a live centre. Write $P_{xy}$ for the joint posterior probability of leaf bits $x,y$, and $p_i$ for each leaf's chance of working. The two held payoffs are $1$ and $p_1+p_2$. Live observation gives $1+P_{11}$. Since $p_1+p_2=1+P_{11}-P_{00}$, the gain is

$$
\min(P_{00},P_{11}) =
\begin{cases}
 P_{00} & p_1+p_2\ge 1,\\
 P_{11} & p_1+p_2<1.
\end{cases}
$$

The [Target 1 sketch](../../TARGETS.md) gives the correct first branch for independent posterior bits. In general $P_{00}=(1-p_1)(1-p_2)+\operatorname{Cov}(X_1,X_2\mid\text{information})$. Even independent bits on each fresh draw can acquire posterior dependence through a hidden common redraw time.

For a single boundary with fair draws and redraw probability $1/2$, start at $111$ and observe that the centre is still live. The posterior copy probability is $(1/2)/(1/2+1/4)=2/3$. The leaves retain $11$ on a copy and are independent fair bits on a redraw. Thus $p_1=p_2=5/6$ and the gain is $1/12$. The product of failure marginals gives $1/36$ and the covariance supplies $1/18$.

The effect persists in the slow-redraw limit. Start at $111$ and observe the centre live through $m$ more boundaries with no further leaf reports. The probability of no redraw conditional on this history is $((1-r)/(1-r/2))^m$. For $rm\to\log 4$ it tends to $1/2$. Each $p_i$ tends to $3/4$, so the product is $1/16$ while the gain tends to $1/8$.

## What the younger leaf is worth

Take fair draws, an exactly observed centre and arbitrary integer leaf ages $d_1,d_2\ge0$. Put $d=\min(d_1,d_2)$. Choose both leaves if the centre is dead or the younger leaf reports live. Otherwise choose the centre. This rule attains the best expected number of live transmissions even against a controller told all redraw dates.

Indeed, with a live centre, if no redraw occurred in the last $d$ boundaries then the younger bit is known. It decides the comparison for either state of the other leaf, allowing ties. If a redraw occurred, both leaves are independent fair bits conditional on the dates and observations. Both held actions then earn one in expectation and live observation earns $5/4$. A dead centre always permits an optimal choice of both leaves. The latest centre bit is fair independently of the dates, so the unconditional loss is $[1-(1-r)^d]/8$.

For scaled ages $\alpha_a=0$, $\alpha_{b_1},\alpha_{b_2}\ge0$ the corresponding limiting live and held values are

$$
Y=\frac98,\qquad H=1+\frac18\exp\!\big(-\min(\alpha_{b_1},\alpha_{b_2})\big).
$$

Here $Y$ averages $5/4$ for a live centre with $1$ for a dead one. An actual centre report of positive integer age $a_a$ changes the attainable value by at most $2[1-(1-r)^{a_a}]=o(1)$. Give the upper bound the current centre and use its rule with the latest reported centre for the lower bound. The two decisions agree whenever there has been no redraw since that report. These calculations score live opportunities. A delivery interpretation also requires the corresponding service and buffer assumptions.

The [exact calculation](../../scripts/experiments/age_census.py) checks 49 independent posterior pairs and both dependent examples. At $r=1/2$ it sums 18,056 stationary mask paths for $0\le d_1\le d_2\le3$, grouping them by 1,240 report histories. Maximizing the mean action payoff in each history agrees with the rule and the predicted unconditional loss for all ten age pairs.

## Connected nodes

- Uses [Which delays actually cost throughput?](../proofs/multi-mixed.md)
- Enables [When do two stale reports cost a delivery?](../../causeways/age.md)
- Refuted by [When can one choice serve every completion?](../oracles/age-census.md)
- [Research index](../../INDEX.md)
