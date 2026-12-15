---
id: "friction-tree-detect"
title: "A backlog threshold stays within a constant factor of optimal"
state: "S5"
track: "direct"
status: "refuted"
branch_budget_remaining: 3
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-tree-detect"]
enables: ["oracle-tree-oracle", "oracle-tree-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/tree_detect.py", "command": "python scripts/experiments/tree_detect.py", "last_exit_code": 0}]}
extension_hooks: []
---

# A backlog threshold stays within a constant factor of optimal

**Target 3, rung 3. Refuted claim.** A threshold on backlog above a fixed baseline is always optimal, or within a universal factor of optimal, for detecting a service drop. The [matched optimum](../proofs/tree-detect.md) gives a counterexample at exactly equal good-link mean run lengths. This is a claim about a local stopping statistic. The [queue forwarding rule](../sea/tree-model.md) also involves ETX, a positivity test and any received downstream reports.

## When the recursions really coincide

Write $p>q$ for the pre- and post-change ACK probabilities in $(0,1)$, $u=\log((1-q)/(1-p))$ and $v=\log(p/q)$. A failure contributes $u$ to the log likelihood ratio and an ACK contributes $-v$. Thus a queue with real work, input $a$ before each service and unit potential service $X_i\in\{0,1\}$ evolves by
$$
 Q_i=(Q_{i-1}+a-X_i)^+,\qquad Q_0=0.
$$
Take $a=u/(u+v)$ and multiply $Q$ by $u+v$ to recover the reflected log likelihood exactly. Conversely, if $cQ$ is that process on every ACK word, the first failure gives $ca=u$. After sufficiently many failures one success has no reflection, giving $c(1-a)=v$. These determine both constants. A finite capacity that never clips the path before its alarm suffices. Each potential service bit must be available. This statistic can be computed locally from the observed ACKs as virtual work when there is always a packet. It does not require the radio to serve fractional packets.

For $3/4$ dropping once to $1/4$ this input is $1/2$ and $2Q$ is the integer CUSUM. For example, after the word failure, success, the virtual backlog is zero. One whole arrival per attempt leaves one packet in a sufficiently large real buffer.

## A physical queue at the same false rate

Give the detecting node one packet before every reserved data turn. Start empty, use the incumbent until the alarm and measure residual backlog after service against a constant zero baseline. The node reads its own backlog and hears its own immediate ACK. It may leave for the known alternative of quality $1/2$ on its next turn. There is no remote queue observation, control traffic or unobserved idle service. Fix a positive integer threshold $m$, capacity $K=m+1$ and per-packet retry cap $R=m+1$.

Up to and including the alarm there is room for the next admission. Until the $m$th failure no packet can have exhausted its budget, even if all those failures hit one packet. Induction now gives $Q_i=Q_{i-1}+1-X_i$. The alarm is exactly the $m$th cumulative failure. Under a good link its mean run is $4m$. Its worst expected post-change failures equal $m$ since all nonempty histories leave weakly fewer failures to go. The worst mean delay is $4m/3$.

At $m=5$, this gives one false alarm per 20 good attempts under independent restart, worst delay $20/3$ and five failures. The [optimal level two rule](../proofs/tree-detect.md) on that very stream has the same good mean, delay $28/9$ and $7/3$ failures. More generally set
$$
 m=\frac{3(3^h-1)-2h}{4}.
$$
This is integral since $3^h\equiv(-1)^h$ modulo four. The ratio of failure costs is
$$
 \frac{m}{(3/4)(2h-1+3^{-h})},
$$
unbounded as $h$ grows. Each individual comparison has fixed probabilities, finite capacity and finite retry cap. The family varies both resource bounds. At fixed $K,R$ the argument does not extend past clipping or cap loss. For instance $R=1$ leaves zero residual backlog after every attempt on this input.

The [script](../../scripts/experiments/tree_detect.py) checks $m=5$ against [packet execution](../../scripts/experiments/tree_sim.py) through the first crossing on all nine-bit prefixes. It keeps the incumbent fixed to read the queue up to the alarm. A remote observer would have to pay for queue reports and account for their delay. An actual local queue sender with two direct sinks instead compares ETXs whenever a positive weight exists, as calculated in the [first-switch proof](../proofs/tree-detect.md). The counterexample neither assigns it a cumulative threshold nor compares repeated routing throughput. For the classical likelihood statistic and the two false-alarm criteria see [prior work](../oracles/tree-literature.md).

## Connected nodes

- Uses [How many failures before the first switch?](../proofs/tree-detect.md)
- Enables [Independent checks on local feedback and the crossover](../oracles/tree-oracle.md)
- Enables [What was checked in the local feedback cycle](../oracles/tree-audit.md)
- [Research index](../../INDEX.md)
