---
id: "oracle-tree-remote"
title: "Stress tests for delayed feedback and occupancy histories"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: null
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-tree-fix", "proof-tree-ack", "proof-tree-clk", "proof-tree-rate", "direct-tree-hard", "friction-tree-rate"]
enables: ["oracle-tree-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/tree_remote.py", "command": "python scripts/experiments/tree_remote.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Stress tests for delayed feedback and occupancy histories

**Pass within the stated models.** The independent [replay and counting script](../../scripts/experiments/tree_remote.py) uses exact fractions and imports none of the five experiment modules. Run it with Python 3. The five original scripts also passed. The checks below cover particular instances and logic needed by the proofs. The asymptotic rates, complexity reductions and general optimality claims remain written arguments.

## Which receipt was available?

For the [two-path calculation](../proofs/tree-ack.md) the probability of success on one path at specified dates $s_1<\cdots<s_k$ is
$$
\frac14\prod_{j=2}^k\left(\frac{1+(1-r)^{s_j-s_{j-1}}}{2}\right)^2 .
$$
Subtract intersections to impose failed tests. For a fixed command and observation prefix multiply the two path masses. Optimize in each cell, branching on a result only when its lag expires. At $r=1/2$, lag two and eight epochs this gives $2313953/8388608$ for the optimum and $33011/131072$ for scans of period three, agreeing with the hidden-mask recursion.

The lower bound pairs continuations after fixing the private tape and masks through $t-2\ell$. This determines the commands through $t-\ell$. If none of the changed outcomes was selected, induction determines the same remaining commands through $t$. The loss being bounded uses scores conditional on both path histories. Recomputing scores conditional on the hidden pairing event would invalidate the argument. The square-root gap is to both path histories with pretraffic monitoring. A separate gap to delayed link reports survives at a positive finite scaled lag.

In the [common-clock calculation](../proofs/tree-rate.md) the analogous test window has length at most the delay. This keeps every test in the window independent of a fresh singleton drawn at its start. A longer window could react to that draw. The [four-route example](../friction/tree-rate.md) gives $1/2$ for combined information and $15/32$ for the better individual stream. Treating receipts as a fixed extra report delay fails.

## How old is the evidence?

The [independent-clock queue proof](../proofs/tree-clk.md) grants the exits to bound entry forecasts. The script also tested the bound **without** that grant on 130,760 distinct command and occupancy prefixes, including idle choices. It used two fair routes, four epochs, two slots and $r=1/2$. At an empty relay a last fill of age $k$ gave posterior entry probability at most $1/2+2^{-k-1}$. With no fill the cap was $1/2$. Two relays draining together after fills three epochs and one epoch earlier gave forecasts $9/16$ and $3/4$. Discharge time alone misses this difference.

The joint bound needs both a limit on filling opportunities and a charge for attempts after long gaps. A fill's future discharge clock starts at a dead exit. Conditioning on a later decision to use that route could bias the clock. Counting all possible witness dates from the fill avoids this selection. For the paid construction, conditioning through $t-2W$ leaves each candidate route quiet until its probe. Disjoint route paths determine the certificates. Conditioning on the first recovery date still leaves the subsequent innovations fresh. This uses synchronized reliable queue bits in reserved slots and separate automatic exit retries.

### Can a finer clock spoil the coarse replay?

For one store the script closes the reachable states under every offer word and every allowed bit change. It tracks both queues, the bits, the remaining spacing restriction and the next-use deadline. A redraw preserving a bit only narrows the allowed paths. For group length, slot count and reuse window $(2,2,2),(3,3,4),(4,2,3)$ the search exhausted 334 states and 3,048 transitions with no erroneous reading. This covers arbitrary trace lengths at those parameters.

Removing either exclusion from this replay permits an error. Take two fine epochs per group, two slots and reuse window two. Start with both links live and offer only in the second slot. During the repeat the exit dies and the physical queue fills. The virtual queue is empty. Let the entrance die before the next offer, keeping the exit dead.

* Without spacing, offer again in the next group.
* Without the reuse deadline, insert three idle groups and let the entrance die just as the next group begins.

At that offer the physical queue stays full and the true coarse queue stays empty. The correction hides the discrepancy only on idle slots. These failures explain the two probability charges in the limit proof.

## Which objective was checked?

For the [buffered star](../proofs/tree-fix.md) a separate stationary calculation tracked the previous mask and actual occupancies. The decision used only the centre reports and the two occupancy counts. Subtracting centre departures recovered the new leaf count on every transition. Counting actual departures and attempts, the common and independent clocks gave $(1791,6083)/1600$ and $(48161,165829)/43120$ per slot. Idling on the full leaf pair gave $(1763,5823)/1600$ on the common clock. These verify feasible policies. Optimality also needs the Bellman checks, including gain preservation before entry to any recurrent class.

For [interference](../direct/tree-hard.md), a three-vertex star with priors $(1/3,1/2,1/4)$, ages $(0,1,2)$, centre first, and common redraw probability $1/2$ gave 64 report cells. Enumeration of 512 mask paths agreed with the history filter in every cell. Full histories yielded $163/192$ and latest bits alone $323/384$. The linear zero-loss test uses full support. The counting results concern unbuffered scheduled rewards.

None of these checks transfers the occupancy price bound to the [local radio](../sea/tree-model.md). The queue experiment censors immediate successes and imposes unlimited retries. The local sender hears selected acknowledgements and can discard a packet at its cap. The [price comparison](../proofs/tree-clk.md) with free current masks is exact on the live side here. The general premium with shared relays remains open.

## Connected nodes

- Uses [Which delays cost deliveries through finite buffers?](../proofs/tree-fix.md)
- Uses [The value of delayed path receipts on independent link clocks](../proofs/tree-ack.md)
- Uses [Independent clocks let queues approach live service](../proofs/tree-clk.md)
- Uses [When learning from departures costs a square root](../proofs/tree-rate.md)
- Uses [Which stale reports cost throughput under interference?](../direct/tree-hard.md)
- Uses [A fixed identification delay accounts for combined reports and receipts](../friction/tree-rate.md)
- Enables [What was checked in the local feedback cycle](tree-audit.md)
- [Research index](../../INDEX.md)
