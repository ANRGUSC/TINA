---
id: "anchor-age"
title: "A conflict, a silent entrance and a masked change"
state: "S0"
track: "anchor"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["anchor-return", "proof-multi-mixed"]
enables: ["causeway-age"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_census.py", "command": "python scripts/experiments/age_census.py", "last_exit_code": 0}, {"path": "scripts/experiments/age_series.py", "command": "python scripts/experiments/age_series.py", "last_exit_code": 0}, {"path": "scripts/experiments/age_mask.py", "command": "python scripts/experiments/age_mask.py", "last_exit_code": 0}]}
extension_hooks: []
---

# A conflict, a silent entrance and a masked change

Keep these three small tests separate. The first has no backlog. The second has unit stores. The third counts the failed transmissions made by residents. All draws are independent across dates and the whole current mask persists until a common redraw.

| Test | Available observation | Quantity to reproduce |
|---|---|---|
| A live centre versus two mutually compatible leaves | Leaves fair on a fresh draw, with posterior copy probability $2/3$ from both live | In units of $1/12$ the posterior masses are $1,1,1,9$. Live reward is $21/12$ and the best held reward is $20/12$. |
| Two parallel paths of two independent fair links each | Pre-slot occupancy, one offer, no admission or delivery receipt | In the slow-redraw limit the queue rate is $25/72$. With a current mask it is $7/16$. |
| The correlated three-relay draw | Quotas one on $AB$ and one on $C$. Each two-live mask has mass $9/32$, all other masks $1/32$ | At rate $25/16$ the queue sender pays $173/275$ extra attempts per delivery over an informed sender. |

For the first case observe a single step with redraw probability one half, starting with all links live, and a current live centre. In the second and third use fixed epochs of at least two slots, send before exit service, retry residents every slot and count final drain. Let the redraw probability decrease to zero with a diverging expected number of redraws. On the third test entry links are reliable. Each relay has one place. The quotas limit new offers. Every resident, including a new admission, attempts its exit every slot. The queue sender sees pre-slot occupancies only. The sender informed of the mask sees it before the first action. The original [notification test](return.md) supplies less information.

From the routing directory run each file with Python. Inspect `conflict.shared_step` in [age_census.py](../scripts/experiments/age_census.py), `queue_only` and `live` in [age_series.py](../scripts/experiments/age_series.py), and `three_relay` in [age_mask.py](../scripts/experiments/age_mask.py).

## Connected nodes

- Uses [Can a sender keep the same schedule after silence?](return.md)
- Uses [Which delays actually cost throughput?](../nodes/proofs/multi-mixed.md)
- Enables [When do two stale reports cost a delivery?](../causeways/age.md)
- [Research index](../INDEX.md)
