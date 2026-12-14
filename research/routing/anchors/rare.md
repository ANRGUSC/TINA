---
id: "anchor-rare"
title: "What one rare redraw can cost"
state: "S0"
track: "anchor"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-epochs", "proof-segments", "proof-horizon", "proof-queue-epochs"]
enables: ["sea-rare-residual", "proof-rare-local", "proof-rare-general", "proof-equal", "proof-rare-held", "proof-rare-special"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "anchors/scripts/rare_anchors.py", "command": "python anchors/scripts/rare_anchors.py", "last_exit_code": 0}]}
extension_hooks: []
---

# What one rare redraw can cost

Let $D_E=R_E-Q_E$ be optimal held minus optimal queue-only expected
drops. Subtracting three drops per all-dead epoch from both leaves
$D_E$ unchanged. Use the [three-relay rules](../nodes/proofs/segments.md)
with A, B, C encoded by $1,2,4$, mask weights $(1,5,5,5,5,5,5,1)/32$
and report ages $(1,2,3)$ unless specified. Each epoch has three offers.
A change loses one offer. All occupied relays try to exit after each
admission opportunity, including during a change. Queues have one
place each and carry across epochs.

## 1. No redraw

At $p=1$ the monitoring reports reveal the whole mask. Start on A with
empty buffers. For $E\ge3$, both classes can fill all three buffers
on the dead mask, saving three drops against the baseline. On nonempty
masks the held sender pays once if A fails, of total mass $15/32$.
The queue sender tries A, B, C until success. It pays once on that
same event and once more on mask 4, of mass $5/32$. Interchanging B
and C preserves this mass. The [frozen lower bound](epochs.md) proves
optimality. Thus the two expected residuals are $12/32$ and $17/32$,
giving **$D_E=-5/32$**. At $E=3$ the raw losses are $21/32$ and $26/32$.

## 2. A repeated dead draw has no new storage

Start empty and hold A, B, C once each on mask 0. Redraw 0 and repeat
the commands. The drops per epoch are $(2,2,2,3,3,3)$. The two
three-epoch residuals are $-3$ and $0$. Charging $-3$ for each draw
would count each buffer twice. Once all buffers are full, any new
command on mask 0 costs three, so repositioning is free relative to
the baseline. If the next mask is 1, commanding A costs one while
commanding C costs three, regardless of which route was installed.

## 3. One failure report leaves two possible live targets

After a long run on mask 7, take empty queues, installed A and recency
order A, B, C. Condition on a redraw into epoch 0 with A bad and on
copies into epochs 1 and 2. The controller receives no flag. Keep the
epoch 0 action fixed at A. At epoch 1 only the new A bit has arrived.
Try B. At epoch 2 the B bit from epoch 0 has arrived, so stay on B
if it worked and otherwise switch to C. Recency can react within a
single epoch.

| New mask | Conditional weight | Held drops by epoch | Recency drops by epoch |
|---:|---:|:---:|:---:|
| 0 | $1/16$ | $2,2,2$ | $1,2,3$ |
| 2 | $5/16$ | $2,1,0$ | $1,0,0$ |
| 4 | $5/16$ | $2,2,1$ | $1,1,0$ |
| 6 | $5/16$ | $2,1,0$ | $1,0,0$ |

The conditional means are $61/16$ and $26/16$. The gap is $35/16$.
On mask 4 the held sender fills B despite its failure. The switch
uses one offer and the last offer bounces. Leaving B costs one more
in epoch 2. Recency has filled A and B by the end of epoch 0.

## 4. All three ages equal one

Now the full epoch 0 mask arrives before the second command. On mask 4
choose C at once and keep it, losing $(2,1,0)$. Use the previous
commands elsewhere. The held mean becomes $51/16$ and the gap falls
to $25/16$. This saves $2\cdot5/16$.

With the first action fixed, these held means are minimal for the
conditional three-epoch test. Every nonempty branch costs at least
three and the dead branch costs at least six. With mixed ages a common
second command must fail on at least one of masks 2 and 4, adding at
least two drops there. The table attains this bound. The conditional
test assigns no value to the terminal state, so these means alone
cannot price a redraw in a longer experiment.

## 5. Opposite signs at the same expected number of redraws

Return to ages $(1,2,3)$ and stationary monitoring. Take $c=1/8$ and
$p=1-c/E$. The [finite crossing brackets](../nodes/proofs/horizon.md)
give a short sign check. At three epochs $23/24>0.958331591$, while
at four epochs $31/32<0.969385529$. The [single crossing](../nodes/proofs/segments.md)
therefore predicts the following signs.

| $E$ | $p$ | Exact $D_E$ | Lower loss |
|---:|---:|---:|:---|
| 3 | $23/24$ | $-571426807/89060441849856$ | Held |
| 4 | $31/32$ | $1844374646488693/576460752303423488$ | Queue |

Run [rare_anchors.py](scripts/rare_anchors.py) for exact JSON. The
script replays slots and computes the last two gaps without importing
a solver. Each held decision groups hidden histories by reports.
For consecutive masks $u,v,x$ dated $t-2,t-1,t$, the next report
reveals $C(u),B(v),A(x)$. The code retains all compatible occupancies,
sums the weighted continuations, then minimizes over commands.
[Recency is optimal](../nodes/proofs/queue-epochs.md) at both test
points. Two finite signs do not determine the limiting threshold.

## Connected nodes

- Uses [What survives a third relay epoch?](epochs.md)
- Uses [One crossing at every horizon of at least two epochs](../nodes/proofs/segments.md)
- Uses [Exact crossings with delayed reports and carried packets](../nodes/proofs/horizon.md)
- Uses [When remembering the last exit test is optimal](../nodes/proofs/queue-epochs.md)
- Enables [From Bellman residuals to a uniform horizon error](../nodes/sea/rare-residual.md)
- Enables [Exact queue loss and its limit under rare redraws](../nodes/proofs/rare-local.md)
- Enables [A limiting crossover for every fixed vector of positive report ages](../nodes/proofs/rare-general.md)
- Enables [Four occupancy counts when all report ages agree](../nodes/proofs/equal.md)
- Enables [An optimal response to isolated redraws at ages one, two and three](../nodes/proofs/rare-held.md)
- Enables [How the five redraw checks connect to packet transitions](../nodes/proofs/special.md)
- [Research index](../INDEX.md)
