---
id: "proof-epoch-memory"
title: "A finite controller can need arbitrarily old reports"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["oracle-epochs", "sea-epoch"]
enables: ["proof-horizon", "causeway-epochs", "proof-rare-general", "oracle-rare", "hybrid-rare", "sea-rare-reports", "direct-held-support"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/epoch_memory.py", "command": "python scripts/experiments/epoch_memory.py", "last_exit_code": 0}]}
extension_hooks: []
---

# A finite controller can need arbitrarily old reports

At copy probability $p=1/2$, **no fixed number of recent report batches suffices for optimal held routing at every horizon**, even if the controller remembers all its actions. Yet a finite state suffices. With three or more epochs left, the same state-dependent decision is uniquely optimal at every remaining horizon. The final two decisions have different rules.

Use the [three-relay model](../direct/relay-hold.md) with one lost offer per change, unit relay buffers, ages $(1,2,3)$, three slots per epoch and $E$ traffic epochs. The controller sees every arriving report and its own actions. It receives no queue or delivery feedback. We minimize expected lost offers, counting setup and rejection.

## An old report that still matters

Read mask bits in ABC order. The initial string contains ABC at $-3$, AB at $-2$ and A at $-1$. At each later boundary the new triple contains A, B, C at their respective delays. The following two histories occur with positive probability at $E=6$. Entries in the last column are **conditional excess drops times 448** for choosing A, B, C at the final epoch.

| Initial | Updates in order | Forced first five routes | Final route | Excess |
|---|---|---|---|---|
| `000010` | `000 100 100 100 000` | BCAAA | C | $(365,15,0)$ |
| `000010` | `000 110 100 100 000` | BCAAA | B | $(476,0,111)$ |

The only differing bit is B's report from epoch 0, received at epoch 2. After choosing B in epoch 0 the controller never returned to it before the final decision. If B was working then, its queue is still empty. Otherwise the subsequent reports show it stayed full through the latest reported B epoch. It may have cleared since then. This changes the value of going back to B.

For every $E\ge6$, put $E-4$ copies of `100` between the second update and the final `000`. The same pair of final decisions is forced. The first two routes are B, C followed by $E-3$ choices of A. The proof below certifies all those choices, including strict optimality of the entire common prefix.

The last $E-3$ report batches therefore agree. A rule with just that suffix and the route history must make the same last choice. Changing an earlier action to record the missing bit already incurs a strict loss. Every finite horizon has finitely many deterministic policies, so mixing such policies with private randomness cannot achieve the optimum either. This concerns retaining raw suffixes. A controller can preserve information from older reports in a finite summary.

## A state that retains the relevant queues

[epoch_memory.py](../../scripts/experiments/epoch_memory.py) keeps one queue vector per compatible hidden pair of masks. It generates the states directly by closing all initial reports under every action and every update. The script has no dependency on another solver.

At epoch $t$ write $z,u,v,x$ for masks at $t-3,t-2,t-1,t$. The latest fully observed mask is $z$. The controller also knows the AB bits of $u$ and the A bit of $v$. Exactly eight completions of $(u,v)$ are possible, indexed by $(u_C,v_B,v_C)$. Use the state

$$
s=(z,u_{AB},v_A,(q_{u,v})_{u_C,v_B,v_C},i),
$$

where $i$ is the installed lane and $q_{u,v}$ gives the true pre-offer occupancy if that pair is the completion. Initially all eight vectors are empty, A is installed and there are 64 choices of the reported bits.

Put $K(y,y')=32\mathbf1_{y=y'}+w(y')$ with $w=1$ on the all-zero and all-one masks and 5 otherwise. Each row sums to 64. The conditional mass of a completion is $K(z,u)K(u,v)/m(s)$, with $m(s)$ the sum of these products over the eight completions. The fully observed $z$ separates the newer masks from all older ones by the Markov property. Past actions, determined by the available reports and private coins, reveal no hidden service outcome.

For each action and the next report $(x_A,v_B,u_C)$, the new reported components are $(u,v_{AB},x_A)$. For every hidden triple $(v_C,x_B,x_C)$ the old queue entry is known. Replaying the action for three slots under $x$ supplies the new entry. Hence the state update is deterministic given the report. The probability of this branch to state $s'$ is

$$
 P(s'\mid s,\text{action})=\frac{K(z,u)m(s')}{64m(s)}.
$$

Indeed the report fixes $u$ and the remaining sum over $v,x$ is $m(s')$. Expected stage loss uses the same sum, weighting each replay loss by $K(z,u)K(u,v)K(v,x)/(64m(s))$. This proves by induction both the queue interpretation and the sufficiency of the state. Every update has positive probability and every route can be commanded. The closure consists of exactly 490 states. It represents all histories possible under any policy, including deviations.

## A finite certificate for every remaining horizon

Let $T$ be the minimum over the three actions of expected current drops plus expected continuation. Set $V_0=0$ and $V_n=TV_{n-1}$. The script computes $V_n(s)$ with common factors cleared by multiplying by $m(s)64^n$. It makes 100 exact backups.

* At one epoch left, 32 states have ties. At two epochs left, all minimizers are unique. The sets of minimizers differ from the three-epoch rule at 60 and 20 states respectively.
* From 3 through 100 epochs left, every state has the same unique minimizing action at all these horizons. Denote the resulting policy by $\pi$, with kernel $P$ and operator $T_\pi f=d_\pi+Pf$.
* At $V=V_{99}$ every alternative action costs more than $2^{-11}$ above the minimizing action. For $\delta=T_\pi V-V=V_{100}-V_{99}$, its span $\max\delta-\min\delta$ is less than $2^{-50}$.
* From every state, three steps of $\pi$ can reach each of 24 common destinations. On any such path the masses in the transition formula telescope. Since $1\le m(s)\le64^2$ and $K\ge1$, its probability is at least $1/64^5=2^{-30}$.

Pick one common destination and set $\epsilon=2^{-30}$. Every row of $P^3$ contains at least $\epsilon$ on that destination. Removing that shared mass leaves rows of mass $1-\epsilon$. Consequently $\operatorname{span}(P^3 f)\le(1-\epsilon)\operatorname{span}(f)$. A single stochastic step cannot increase span.

Now follow $\pi$ for $k$ steps with terminal value $V$. The change in value is $T_\pi^k V-V=\sum_{j=0}^{k-1}P^j\delta$. Grouping the sum in threes and bounding the geometric series gives

$$
 \operatorname{span}(T_\pi^k V-V)
 \le \frac{3}{\epsilon}\operatorname{span}(\delta)
 <3\cdot2^{-20}<2^{-11}.
$$

Replacing $V$ by $T_\pi^k V$ changes any two actions' cost difference by at most this span, because each action averages the change under a probability distribution. The strict gap at $V$ persists for every $k$. Thus $\pi$ minimizes at every $T_\pi^k V$, which inductively gives $V_{99+k}=T_\pi^k V$. Together with the finite backups this proves the decision rule for every horizon of at least three remaining epochs.

## Checking the repeating histories

Starting at `000010`, follow B, C, A, A under updates `000`, either `100` or `110`, then `100`, `100`. The script checks that the policy $\pi$ forces all four actions on both paths. Each resulting state returns to itself under A and another `100`, with A uniquely optimal under $\pi$. This verifies any number of extra repetitions. At two epochs left A is again uniquely optimal in each state. Update `000` then produces the final margins in the table.

The proof uses the finite integer checks in the script and the span bound above. It applies at $p=1/2$. It does not assume that an observation from the remote past is equally valuable at other copy probabilities.

## Connected nodes

- Uses [Nine-offer checks of report memory and queue rules](../oracles/epoch-oracle.md)
- Uses [What one held relay command costs](../sea/epoch.md)
- Enables [Exact crossings with delayed reports and carried packets](horizon.md)
- Enables [When does local routing beat the best held route?](../../causeways/epochs.md)
- Enables [A limiting crossover for every fixed vector of positive report ages](rare-general.md)
- Enables [Finite brackets through 1,600 epochs and a hidden-date test](../oracles/rare.md)
- Enables [A finite error bound from all 1,470 action comparisons](../hybrid/rare.md)
- Enables [Propagating error through reports with vanishing probability](../sea/rare-reports.md)
- Enables [How much an extra held delivery costs](../direct/held-support.md)
- [Research index](../../INDEX.md)
