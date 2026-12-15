---
id: "proof-multi-graph"
title: "An exact certificate for hidden changes on a matching graph"
state: "S2"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-16"
depends_on: ["proof-multi-limit", "sea-multi-drift", "proof-spare-circuits"]
enables: ["proof-multi-uniform", "friction-multi-basis", "oracle-multi-return", "proof-multi-alarm", "proof-multi-complete", "causeway-multi", "anchor-return", "friction-return-low", "proof-return-gap", "sea-return-probe", "proof-return-frontier", "sea-return-compare", "sea-return-mass", "friction-return-completion", "proof-return-flag", "proof-return-rank", "proof-return-spares", "proof-return-unequal", "sea-return-rank", "proof-age-transfer"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/MultiDrift.lean", "theorems": ["Routing.MultiDrift.Plan.simultaneous", "Routing.MultiDrift.Mean.fair", "Routing.MultiDrift.combine", "Routing.MultiDrift.Certificate.ceiling", "Routing.MultiDrift.Certificate.probes", "Routing.MultiDrift.Certificate.discovery", "Routing.MultiDrift.Certificate.reset", "Routing.MultiDrift.Certificate.redraw", "Routing.MultiDrift.Certificate.flag", "Routing.MultiDrift.Certificate.drift", "Routing.MultiDrift.Certificate.range", "Routing.MultiDrift.Certificate.horizon", "Routing.MultiDrift.Certificate.finite"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["H71"]
---

# An exact certificate for hidden changes on a matching graph

A queue sender cannot condition its decisions on the last true change date. A proof can. The distinction determines which actions a finite optimization must keep together, and when a solution can actually be played.

Use [unit matching queues](matching-queue.md) with free changes, saturated offers and an aggregate objective. There are $d$ usable labels. On a fresh draw the exit mask is sampled independently of the past, from a fixed full-support distribution on the $2^d$ masks. The bits within that distribution can be dependent. Each epoch of $b\ge2$ slots after the initial draw copies the mask with probability $1-r$, otherwise redraws. Policies may idle, remember everything observed and coordinate every slot. The controller sees the queues and knows its actions. Delete rejections, as they give no information. We maximize
$$
 \lambda y-f,\qquad \lambda\ge0,
$$
where $y$ is expected admissions per slot, equivalently deliveries including terminal recovery, and $f$ is expected failed exits per slot. The price is $2+f/y$ at positive rate. Work in the limit $r\to0,\ Er\to\infty$.

**Result.** The linear program below gives an upper bound for the score of every policy. It is exact with a redraw flag **after the opening slot**, and exact without flags if its optimal rows pass the return test below. The latter holds automatically on [complete graphs with iid common bits](multi-uniform.md). For general graphs we retain a separate [two-sided convergent approximation](multi-limit.md). No universal success of the smaller return test is assumed.

## The two kinds of rows

The state $x=(F,L)$ records the sets of failed and working labels **tested since the latest actual draw**, through the end of an epoch. These disjoint sets give $3^d$ possible states. $F$ is exactly the current set of residents. Untested bits have their fresh conditional law given these marks. To see this, condition on the flags, private tape and observations. Replacing any completion of unseen bits by another leaves all previous actions and observed outcomes since the last draw unchanged. This argument also permits simultaneous batches chosen from the past. No graph action can reveal only part of a batch in time to change the rest.

Minimize $g$ over a real scalar and real numbers $V(x)$ with $V(\varnothing,\varnothing)=0$. Here $V$ is the relative value of starting in a state. Write $P_a V$ for its conditional mean after a row. Impose two sets of inequalities.

1. **Probe.** Test one unmarked label under the current conditional law and add its outcome to the marks. This row has zero elapsed time and zero reward. Require $V(x)\ge P_a V$. There are at most $d$ consecutive probes.
2. **Hold.** Choose a sequence $A_1,\ldots,A_b$ of matchable subsets of $L$, allowing empty sets. Every member of $F$ retries. The reward and inequality are
$$
 R_a=\frac{\lambda}{b}\sum_{i=1}^b|A_i|-|F|,\qquad
                 g+V(x)\ge R_a+P_a V .
$$
   For this row sample a **fresh** mask. Start with no marks. Reveal $F\cup A_1$ simultaneously. As long as every revealed bit agrees with the presumed old outcomes, reveal each next $A_i$ in turn. Return the new marks immediately after the first disagreeing **batch**, or after all batches if none disagrees. A repeated label on a matching prefix has a known outcome. For the announced version stop immediately after the opening batch on every draw.

The time unit is a whole stretch in expectation. The hold reward is paid on the old mask and the transition is evaluated on the new one. On disagreement, later decisions made by the real sender can be bounded by the probe rows. On agreement they must mimic the copy schedule. This forces the waiting cost into the program.

In the announced version later slots can always use a basis of $L$ extending $A_1$, since they do not affect the new-mask expectation. In the hidden version the first batch must retain its position even if empty. A later slot revealing nothing new can be moved to the end and filled from the final union. The stopping law is unchanged and the reward cannot decrease. Thus at most $d+1$ positions need explicit test sets, followed by repeats of a maximum matching from the union. This compression is optional.

## Existence and interpretation

Put $\tau_a=0$ for a probe and $1$ for a hold. The finite occupation program chooses nonnegative row masses $z(x,a)$, with one unit of total hold mass and incoming mass equal to outgoing mass at each state. Maximize $\sum_{x,a}z(x,a)R_a$, with zero reward on probes. Flow conservation applied to the number of marks bounds total probe mass by $d$. The feasible set is compact, and idle holds at the empty state suffice for feasibility. Its dual is the displayed program.

One can choose $g,V$ so that **some row is tight at every state**. Here are details ensuring the scalar value is common even for states never used by an optimal policy. Collapse a string of adaptive probes followed by one hold into an action of unit time. The action set is finite. Any state can reach the empty state by two idle holds with positive probability, since all current residents can succeed on a draw. From empty marks a probe tree reaches any desired probe state on a branch of positive probability. For the collapsed process, any state with positive probability as a hold successor can be reached by first taking that probe branch and choosing the desired hold. Repeated attempts have uniformly bounded expected time by finiteness and full support. The empty state itself is a hold successor.

Discount hold transitions by $0<\gamma<1$, leaving probe transitions undiscounted. Finite backward maximization over the probes followed by one discounted hold gives a contraction with factor $\gamma$. Let $v_\gamma$ be its fixed point. To see a uniform bound on differences of these values, first compare any two possible hold successors. The ability to hit the other state in mean time $T$ costs at most $2T\max|R_a|$ in discounted value, using $1-\gamma^j\le j(1-\gamma)$ and $|v_\gamma|\le\max|R_a|/(1-\gamma)$. From every other state the next collapsed transition takes one step into that same set of successors. Subtract $v_\gamma(\varnothing,\varnothing)$ and take a convergent subsequence as $\gamma\uparrow1$, also taking a limit of $(1-\gamma)v_\gamma(\varnothing,\varnothing)$. Backward induction on the finite probe trees gives the original row inequalities with equality on at least one action per state. Any selection of tight rows yields an invariant flow by taking an invariant distribution of the collapsed chain and expanding its probe visits. Summing inequalities proves optimality. This argument does not require a particular solution returned by a generic LP solver to be tight off its recurrent states.

## Why arbitrary histories obey the upper bound

Condition at the beginning of an epoch on previous true marks, history and the tape. Follow a hypothetical copy. Until a first unmarked test every decision on this path is determined.

* If there is no new test, a copy leaves the state unchanged and earns $R_a$. On a redraw the actual path follows the required batches up to a disagreement, including the whole disagreeing slot. From there every additional observation is bounded in expectation by the probe inequalities. Thus the expected potential change is at most $r(P_aV-V(x))$. This remains true when the sender learns the change flag after opening, with the corresponding shorter transition.
* If there is a new test on a copy, the first such test is certain on that copy. The conditional mean potential cannot increase on the copy. The redraw change is bounded in absolute value by $2\max|V|$. Each actual copy epoch in this case adds at least one mark, so there are at most $d$ such copy epochs per draw.

Add the potential increment divided by $r$ to the score and sum. More explicitly, an ordinary epoch's conditional contribution is at most $g+2r\max |R|$ allowing for its different redraw reward, with the bound on $|R|$ enlarged to cover all slot histories. In the second case the contribution is bounded by a constant, and its **expected** frequency is at most $d(1+Er)/((1-r)E)$. The initial epoch and the telescoping endpoints cost $O(1/E+1/(Er))$. Hence the upper error is $O(r+1/(Er))$ at fixed graph and certificate. The [finite tree proof](../sea/multi-drift.md) gives explicit constants for independent common bits.

## The return test

Choose tight probes or a tight hold at every state. In the hidden case let $P=\bigcup_i A_i$ for a selected hold at $(F,L)$. A redraw with no visible change returns actual marks $(F,P)$, although the sender remembers $(F,L)$. Require the following finite witness for this hold.

* Starting at $(F,P)$, test a sequence of distinct labels from $L\setminus P$ with **tight** probe rows, continuing only on successes. On failure the new bit reveals a change, so use ordinary tight choices from that new state.
* At the end of the success path the **same** hold must be tight. The sequence may be empty.

Reusing the hold is legal because $P$ contains every working label it needs. An especially easy certificate is $V(F,P)=V(F,L)$. Both the transition and reward of this schedule are identical at the two states. In particular, monotonicity under adding working marks suffices, since the hold inequality gives the reverse comparison. The return test also permits cases where the two values differ. We do not discard an old working mark and then pretend its next test is an independent sample.

## Implementing tight choices without a clock signal

Start by testing all labels. The resulting actual marks are known and can be used as the initial state. A tight probe can be implemented by an actual attempt. Once a hold is chosen, perform the prescribed matching sequence each epoch. If its observations differ from the expected copy path, finish that simultaneous batch. The current mask was redrawn, and **only** outcomes since the start of this epoch are used as marks. Follow tight probe rows, possibly over several slots or epochs, before resuming a hold on an epoch boundary. Residents automatically retest without additional first hops. Every unmarked label is vacant after the opening batch. With announcements, every redraw is recognized after that batch and nothing further is needed.

Without announcements, an undetectable redraw may leave only $P$ known. Recheck the witness once every $h=\lceil r^{-1/2}\rceil$ epochs of a hold. A check replaces a bounded number of whole epochs and begins with the hold's known residents still retrying. A surprising failure in the check identifies a change. Reconstruct $(F,P)$ and the observed check outcomes and then follow tight choices. When all checks succeed, the new marks after silence are $(F,P\cup W)$ for the tested witness set $W$. Continue that same hold. On an actual copy all rechecked labels were known working, so this alters no resident. After a silent draw the successful recheck path, or the first failure on it, is exactly the tight continuation specified above. Once this smaller success state has been reached the **same** check remains available on all later copies. Keep the particular hold and its witness in memory. After a later silent redraw the starting marks for this check are again $(F,P)$.

Here is a way to control multiple changes, startup and accidental observations during checks. Restart from a full scan in chunks of $\lceil r^{-5/4}\rceil$ epochs, shortening the final chunk. A scan from any entering queues on a constant mask gives the true failure set of every label. The following comparison uses an ideal process which starts from that full-mask state, resolves probes instantly and advances to the next settled hold at each redraw. On a silent transition use the return witness. All these choices are tight. Conditioned on the settled history, the unexposed bits of the latest draw have their conditional law given its tested bits. This holds because no decision to stop a probe uses a bit it never tested. The definition of the redraw transition pays for simultaneous tests before any choice to stop.

In the ideal process use the current hold reward at each epoch and apply the fresh transition with probability $r$. Summing tight equalities telescopes the expected potential differences divided by $r$. The mean score differs from $g$ by $O(1/(Er)+r^{1/4})$ over the chunks, since the number of endpoints is $O(1+Er^{5/4})$. Neither independence of successive hold states nor convergence to a stationary policy is required.

Couple by the same flags and masks. Exclude chunks with a flag during a startup scan, a check or a subsequent epoch of bounded recovery, or two flags within $2h+O(d+1)$ epochs. After a check use at least one ordinary epoch before rechecking. The first kind of exclusion on predictable check dates has probability $O(r(1+r^{-5/4}/h))$ per chunk. A union bound on pairs adds $O(r^{-5/4}h r^2)$. A flag at the first date can instead be absorbed by drawing the chunk's initial mask from the stationary law, with the same $O(r)$ boundary cost. These bounds vanish uniformly, including for the truncated final chunk. On every other chunk the real and ideal settled actions agree after a bounded response to each visible change and within $h+O(d+1)$ epochs of a silent change. One ordinary matching path is completed before any check after such a change. Endpoint scans, periodic checks and response delays affect an expected fraction $O(1/E+r^{5/4}+1/h+rh)$ of epochs. On excluded chunks charge the full bounded range. This proves attainability by queue feedback alone under the stated test.

## From scores to delivery floors

For a delivery target $\rho$ the least failed exits per slot are bounded below by the maximum of $\lambda\rho-g$ over the program with $\lambda\ge0$ also variable. When each support is attained this is equality, by convexity of the [limiting failure curve](multi-limit.md) and supporting lines. At a right endpoint use the limit of supports from the interior. For the finite program the feasible occupation points form a polygon, so a finite last slope suffices whenever the endpoint agrees. The minimum price is two plus the resulting failure cost divided by $\rho$. A coin between adjacent attaining schedules suffices, and strict interior floors permit vanishing finite repairs.

If a hold certificate fails the test, its bound still applies. The failure alone does not prove a strict gap. The distinction matters on asymmetric graphs, where labels of equal cardinality can have quite different continuation values.

See [MultiDrift](../../lean/Sea/MultiDrift.lean) for the finite batch and history inequalities with common independent bit weights. The general conditional laws and return construction are proved here in prose.

## Connected nodes

- Uses [A convergent finite optimization for arbitrary queue histories](multi-limit.md)
- Uses [A finite upper bound from the first slot that reveals a redraw](../sea/multi-drift.md)
- Uses [One spare on a graph](spare-circuits.md)
- Enables [Two counts price every complete matching graph](multi-uniform.md)
- Enables [Every matchable first probe is tight](../friction/multi-basis.md)
- Enables [Does a silent redraw reveal too much to the optimizer?](../oracles/multi-return.md)
- Enables [How much can a whole graph gain from being told that interference changed?](multi-alarm.md)
- Enables [An exact price calculator for any complete matching graph](multi-complete.md)
- Enables [Can a retry on one route save attempts on a different route?](../../causeways/multi.md)
- Enables [Can a sender keep the same schedule after silence?](../../anchors/return.md)
- Enables [Every tight solution can be monotone in the live marks](../friction/return-low.md)
- Enables [A strict gap after a silent redraw on three correlated relays](return-gap.md)
- Enables [The loss from forcing a single probe](../sea/return-probe.md)
- Enables [When a fifth relay first lowers the price on an asymmetric graph](return-frontier.md)
- Enables [Comparing a failed mark, no mark and a working mark](../sea/return-compare.md)
- Enables [How many working marks survive a fresh draw?](../sea/return-mass.md)
- Enables [Every costless test set can be extended to a basis at no loss](../friction/return-completion.md)
- Enables [How much can perfect change notifications save on an arbitrary graph?](return-flag.md)
- Enables [A return theorem through rank five for fair exits](return-rank.md)
- Enables [Exact hidden prices with few extra relays](return-spares.md)
- Enables [An exact price criterion with unequal exit probabilities](return-unequal.md)
- Enables [Paying for additional tests with a saved retry](../sea/return-rank.md)
- Enables [How much does a wrong live probability cost?](age-transfer.md)
- [Research index](../../INDEX.md)
