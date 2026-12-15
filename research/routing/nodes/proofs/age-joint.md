---
id: "proof-age-joint"
title: "One queue policy beats both held optima below a mean redraw interval"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 1
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-age-log", "proof-age-scale", "proof-age-many", "proof-age-receipt", "oracle-age-robust"]
enables: ["oracle-age-audit"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/AgeJoint.lean", "theorems": ["Routing.AgeJoint.baseline", "Routing.AgeJoint.service", "Routing.AgeJoint.queue", "Routing.AgeJoint.held_price", "Routing.AgeJoint.joint"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/age_joint.py", "command": "python scripts/experiments/age_joint.py", "last_exit_code": 0}]}
extension_hooks: []
---

# One queue policy beats both held optima below a mean redraw interval

**Target 1, rungs 3–5.** In a finite network, with a required delivery rate of $3/4$, one sender using queues alone delivers **more than 0.854** packets per slot at **less than 34** charged attempts per delivery. Even the fastest report-only controller delivers **less than 0.827**. Every report-only controller meeting the floor pays **more than 162** attempts per delivery. That floor is feasible. We charge the queue sender one transmission equivalent per monitored bit every slot and give the other sender its reports for free.

This is an existence result with deliberately explicit parameters. It does not estimate a deployment's failure rate or assert universal superiority of local routing.

## What is being compared

One saturated source, 1,280 parallel relays, one sink. Each route has a separate unit buffer, initially empty. At most one first hop is attempted per slot. Every occupied relay retries its exit every slot, after admission, even if it just received its packet. All exits can operate simultaneously. A full receiver blocks the entrance. Packets stay until delivered. After traffic allow one successful exit per remaining resident with no more offers. Count these attempts and deliveries. Rate divides expected deliveries by $bE$ traffic slots. Price divides expected total charged attempts by expected deliveries.

* There are $E=262144$ epochs of $b=2$ slots. The initial mask is stationary. At each boundary independently redraw **all** bits with probability $r=1/512$, otherwise keep them. On each draw every entrance is live with probability $u=15/16$ and every exit with probability $v=1/2$, mutually independently.
* Held control receives the complete mask history delayed by $A=448$ epochs, with pretraffic monitoring. It can choose any route or idle and must repeat this choice for two slots. It knows the law and has no service feedback. The scaled delay is $rA=7/8$.
* Queue control can act every slot. It reads only 22 pre-slot occupancy bits and uses no mask reports, redraw signal or receipts. The charge of 22 attempts per slot is a price, with no airtime deduction. Both controllers know their own past decisions. Private randomness is independent.

## Why the held floor is feasible but expensive

Put $z_r=(511/512)^{448}$, $p=uv=15/32$, $a=u(1-v)=15/32$ and
$$
 L_r=z_r+(1-z_r)p,\qquad U_r=L_r+(1-z_r)a/2.
$$
Given the reports, either there was no redraw since the latest report or the current mask is an independent fresh draw. A held sender earns at most $L_r$ in expected live opportunities per slot. A working route earns at most two admissions per epoch. An entrance working alone can store at most one. Even with an empty store at every decision, the expected rate cannot exceed $U_r<0.827$.

Whenever possible choose a reported working route unused in the previous $A-1$ epochs. Idle if no such route exists. The chosen store must be empty now. At the report date a working exit cleared it even if it received a packet, or traffic had not started yet. The rule is available when the number $M$ of reported working routes is at least $A$. This count has binomial law with mean 600 and variance $1275/4$. No independence from past actions is needed. On availability the chosen route attains conditional expectation $U_r$. Chebyshev gives a rate at least
$$
 U_r\Pr(M\ge448)\ge U_r\big(1-(1275/4)/153^2\big)>0.815.
$$

Now take **any** held policy with expected rate $y\ge3/4$. Write $\tau$ for admissions behind dead exits per slot and $f$ for failed exit attempts per slot, in expectation. Necessarily $\tau\ge y-L_r$. A resident at an epoch end survives the next epoch with probability $1-rv$ and then incurs $b$ failures. If $m_j$ is mean end inventory, $m_0=0$, then
$$
 bE\tau=rv\sum_{j=0}^{E-1}m_j+m_E,\qquad
 E f\ge(1-rv)\sum_{j=0}^{E-1}m_j.
$$
The first identity counts inventory changes, since new traps stay to epoch end. A terminal resident needs a dead exit, so $m_E\le1280(1-v)=640$. It follows that
$$
 f\ge2046(y-L_r-640/524288)>2046(y-0.69125).
$$
Each delivery also needs two successes. The price is at least $2+f/y>162$ at every eligible rate.

## One policy for both comparisons

Apply the [bounded inventory policy](age-log.md) on $m=22$ fixed routes with target $k=5$ residents. Below five, scan in cyclic order, skipping a full relay by idling. At five, choose the least label from the most recent batch seen to drain if it is empty, otherwise the least empty label. At six, idle. The sender detects discharges by comparing successive queues. At most six residents can remain and there are at most seven data attempts per slot.

At a redraw an old resident has probability $1/2$ of revealing a working exit by draining. Its entrance is independent and invisible while that exit works. A fresh mask has fewer than five working entrances behind dead exits with probability
$$
 p_m=32^{-22}\sum_{j=0}^4 {22\choose j}15^j17^{22-j}.
$$
Otherwise a scan can restore the target stock after the opening sweep. The [finite guarantee](age-log.md) charges short preceding stretches, missing discharges, inadequate masks, startup and every scan. With $D=\lceil(m+1)/b\rceil=12$ and $B=1+(E-1)r$, it gives
$$
 y_Q\ge u\left[1-2^{-5}-2p_m-(D-1)r-\frac1{Er}-\frac{DB}E\right]>0.854.
$$
The charged price is at most $(22+7+6/524288)/y_Q<34$. Even the huge number of unmonitored alternatives is available to the held optimizer. The two held optima can be attained by different policies.

## One receipt bit per epoch reverses this finite comparison

Keep **all the numerical parameters above**. Give the held controller just one additional bit at the next epoch boundary indicating whether the two traffic slots of the last epoch saw at least two departures, in total across the network. Restrict it to six fixed routes and start with the first. Repeat the current route on a positive signal. Otherwise advance cyclically to the next of the six. Ignore the delayed link reports.

On a constant stretch all old residents with working exits leave in the first slot. From the second epoch of the stretch onward, only the selected route can deliver. It delivers twice exactly when both links work. A selected working route delivers twice even in the first epoch. If occupied it delivers its old resident in the first slot and a new packet in the second. Therefore if one of the six works, after at most seven epochs the controller uses a working route and keeps it until the next draw. The first epoch may have supplied a false positive because of other old residents. This accounts for it.

At every epoch the probability that none of the six works is $(17/32)^6$. Charge seven epochs per draw including startup, regardless of the mask. The delivery rate of this held policy is at least
$$
 R=1-(17/32)^6-7[1+(E-1)r]/E
 =1034895575/1073741824 > 0.963.
$$
This beats **every** queue-only sender in the example, since its admission rate is at most $u=15/16$ by the [entrance bound](age-scale.md). At most one entry and six exits are attempted per slot, and at most six final residents drain. The held price is at most $(7+6/(2E))/R<7.27$, or below 7.79 if charged one attempt-equivalent per receipt bit per **epoch**. The displayed queue policy pays at least 22 per traffic slot for observations alone and averages at most one delivery per traffic slot because each delivery requires a separate admission. Thus the price ordering against this particular charged policy also reverses. No assertion of price optimality is needed.

The following independent check exhausts constant masks and starting queues for six routes. The first choice may be fixed by cyclic relabelling. The two sweeps explicitly count exits on unselected routes.

```python
from itertools import product

checked = 0
for entries, exits, stock in product(range(64), repeat=3):
    if not entries & exits:
        continue
    selected = 1
    for epoch in range(7):
        count = 0
        for slot in range(2):
            stock |= entries & selected
            count += (stock & exits).bit_count()
            stock &= ~exits
        if count < 2:
            selected = (selected * 2) % 64 or 1
    assert entries & exits & selected
    assert not stock & exits
    checked += 1
assert checked == 215488
```

## Arbitrarily short positive scaled ages

Fix **any** scaled age $\alpha>0$, exit probability $0<v<1$ and epoch length $b\ge2$. Put $z=e^{-\alpha}$. Choose an entrance reliability
$$
 \frac{z}{1-(1-z)(v+(1-v)/b)}<u<1.
$$
The interval is nonempty. For $d$ routes define $L=z+(1-z)uv$ and $U=L+(1-z)u(1-v)/b$. In the [growing network theorem](age-scale.md) the inequality on $u$ is exactly $U<u$. Choose any $L<\rho<U$. Along $dr\to\infty$, $r\to0$, $Er\to\infty$ and $rA\to\alpha$, held control can meet the floor, yet its cheapest eligible price diverges and its fastest rate tends to $U$. Choose a **fixed** number of monitored routes large enough that the [queue rate](age-many.md) on them exceeds $U$. Data attempts per slot are then bounded, as are fees for those bits at any fixed tariff. Thus one queue policy eventually wins both comparisons. Parameters may depend on $\alpha$. This does not give a uniform win on one fixed graph as delay goes to zero. [Prompt service receipts](age-receipt.md) change the information constraint and can remove the advantage.

## Verification boundary

[AgeJoint.lean](../../lean/Causeway/AgeJoint.lean) imports only `Std`. It verifies the numerical bounds on $L_r,U_r$, the Chebyshev expression, queue rate and charged price, the general price implication from inventory and the simultaneous comparison for rational rates after clearing denominators. The written inequalities also apply to real expectations from arbitrary private randomization. [age_joint.py](../../scripts/experiments/age_joint.py) repeats the arithmetic with exact fractions, also sums the binomial tail and checks the [scaling figure](../../age.svg). Run `python scripts/experiments/age_joint.py` from the routing directory. The stochastic inequalities and policies are written proofs. The script evaluates those bounds, without simulating a network of this size.

## Connected nodes

- Uses [The queue price near the entrance ceiling](age-log.md)
- Uses [Growing the route pool changes the delay threshold and the cost of using it](age-scale.md)
- Uses [How much can queues reveal on many parallel routes?](age-many.md)
- Uses [Delayed departure counts cap the effective age of every report](age-receipt.md)
- Uses [Which comparisons survive paid signalling, receipts and short runs?](../oracles/age-robust.md)
- Enables [What was checked in the age and feedback cycle](../oracles/age-audit.md)
- [Research index](../../INDEX.md)
