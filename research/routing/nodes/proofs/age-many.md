---
id: "proof-age-many"
title: "How much can queues reveal on many parallel routes?"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 1
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-age-series"]
enables: ["oracle-age-robust", "proof-age-log", "proof-age-scale", "proof-age-joint", "proof-tree-clk"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_many.py", "command": "python scripts/experiments/age_many.py", "last_exit_code": 0}]}
extension_hooks: []
---

# How much can queues reveal on many parallel routes?

**Even with arbitrarily many alternatives, the limiting queue rate cannot exceed the reliability of one entrance.** Seeing which entrances accepted their packets lifts this ceiling.

Use the [two-link service and information model](age-series.md) with $d\ge1$ identical parallel routes, one private unit relay on each and at most one entry attempt per slot. Entry and exit probabilities are $0<u,v<1$. All $2d$ bits are independent on each fresh draw. The whole mask copies or redraws together, with redraw probability $r$ per boundary. There are $E$ epochs of $b\ge2$ slots. Each slot admits before trying all occupied exits. The sender sees pre-slot occupancies, its actions and private coins. It gets no receipt, link report or redraw flag. Start empty and count terminal drains.

Put
$$
 a=u(1-v),\quad c=(1-u)(1-v),\quad
 \theta=\frac{a}{a+v},\quad z=1-\theta v.
$$

At fixed $d,b$ as $r\to0$ and $Er\to\infty$, the optimum expected deliveries per traffic slot are
$$
 \boxed{Q_d=u(1-z^d)+\frac{uv}{1-a}(z^d-\theta^d).}
$$

For fair bits the first four values are $1/4,25/72,169/432,359/864$. Since $uv/(1-a)<u$ and $\theta<z<1$, the rate is below $u$ for finite $d$ and approaches $u$ as $d$ grows **after** the traffic limit. With current masks or admission receipts the limiting rate is $Y_d=1-(1-uv)^d$, tending to one. The receipt claim uses the periodic tests in the [series calculation](age-series.md).

## An upper bound for arbitrary histories

Count an opportunity when both links of the selected route work. The absolute discrepancy from deliveries per slot in expectation is at most $dB/(bE)$, where $B=1+(E-1)r$ is the expected number of constant stretches between draws. This is the one-buffer stretch estimate, including draws that reproduce the old mask.

Condition on the redraw calendar, all past masks and the sender's tape at a stretch start. For an upper bound reveal the occupancy each route would have after one attempted send on the new mask. For initial occupancy $q$ and bits $I,J$ at entrance and exit, the revealed bit is $(q\vee I)(1-J)$. This vector determines every actual observation on the stretch. An initially full relay attains its revealed state immediately even if unselected. An initially empty relay stays empty until tested. Once attained, each revealed state remains fixed. Thus even an adaptive schedule can extract no further information on that stretch.

Given the initial vector the reveals are independent. Conditioning on all reveals still leaves independent route masks, with these individual laws for success.

| Initial relay | Probability of revealing empty | Probability both links work given empty |
|---|---:|---:|
| Full | $v$ | $u$ |
| Empty | $1-a$ | $uv/(1-a)$ |

A full reveal gives zero success probability. An emptied resident therefore has priority over any route that started empty. For $k$ initial residents the expected best score is
$$
 G(k)=u[1-(1-v)^k]+(1-v)^k\frac{uv}{1-a}(1-a^{d-k}).
$$
The first term uses at least one discharge. The second uses no discharge and at least one empty reveal among the remaining routes. For $0\le k<d$,
$$
 G(k+1)-G(k)=\frac{uv(1-v)^k}{1-a}(1-v-a)(1-a^{d-k-1})\ge0.
$$

Run an auxiliary system on the same masks that attempts entry on every route every slot. Start it with independent Bernoulli $\theta$ occupancies. It dominates the actual empty start and continues to dominate coordinatewise since the update increases with the old occupancy and the send indicator. At draws its coordinates independently switch from empty to full with probability $a$ and from full to empty with probability $v$. Between draws they stay fixed after the first sweep. Thus conditional on the calendar the auxiliary starting count $K$ at every draw has law $\mathrm{Binomial}(d,\theta)$, independent of the new mask. Monotonicity bounds the mean opportunity in each slot by $\mathbb E G(K)$. The binomial identities
$$
 \mathbb E(1-v)^K=z^d,\qquad
 \mathbb E[(1-v)^K a^{d-K}]=[\theta(1-v)+(1-\theta)a]^d=\theta^d
$$
give the claimed $Q_d$.

## Attainment without knowing the dates

Every $L\ge\lceil d/b\rceil$ epochs starting at epoch one, probe all $d$ routes in fixed order in $d$ consecutive slots. On ordinary slots choose an empty relay whose most recent **observed full-to-empty change** was latest. Rank never-seen discharges last and break ties by label. Idle if all are full. Record changes after every slot, probes included, by comparing successive pre-slot occupancies. An immediate delivery from an empty relay produces no such change.

A fresh draw can follow another immediately. At **each** draw start, regardless of earlier changes, precisely the initially full relays with live exits visibly drain in the first slot. No later discharge is possible on that stretch. A new resident can arise only behind a dead exit. Thus if anyone drained, all those newly empty relays outrank every initially empty one. If nobody drained, all empty reveals have the same posterior and old priorities merely break ties. After a complete probe round within the stretch, the actual occupancies are exactly the revealed vector. Conditional on the old history and that vector, every ordinary choice then maximizes the conditional score. This argument needs neither identification of a silent draw nor independence of old occupancies.

It remains to compare the actual starting counts with the auxiliary ones. Conditional on the calendar, for a fixed route let $e_j$ be their probability of disagreement at the beginning of draw $j$, including startup as draw one. Any stretch lasting at least $2L$ epochs contains a complete probe round. If tested on this stretch, the two states agree at its end unless they differed at its start and both fresh links failed. Independence from the past gives
$$
 e_{j+1}\le c e_j+\mathbf1_{\{\text{stretch }j\text{ has fewer than }2L\text{ epochs}\}}.
$$
Sum through the last draw. The sum of $e_j$ is at most $(1+N_{\rm short})/(1-c)$, where only **completed** short stretches count. Their expected number is at most $2LrB$ by the chance of a further draw within $2L$ epochs of any start.

To weight by length, a disagreement at the beginning of a draw is determined before the future flags. Conditional on its start and past, that stretch has mean length at most $1/r$ epochs, including horizon truncation. Sum over possible start dates and over routes. The expected fraction of epochs in stretches starting with any disagreement is at most $d(1+2LrB)/(Er(1-c))$. Since $0\le G\le1$, this bounds the average difference of the two starting scores.

Charge all probe slots and at most $2L$ epochs per draw waiting for a complete probe round. At finite parameters the policy's expected delivery rate is at least
$$
 Q_d-\frac{dB}{bE}-\frac{d}{b}\left(\frac1L+\frac1E\right)
     -\frac{2LB}{E}-\frac{d(1+2LrB)}{Er(1-c)} .
$$
Taking $L=\max(\lceil d/b\rceil,\lceil r^{-1/2}\rceil)$ makes every error vanish. If a reliable synchronized channel charges a fixed cost per changed occupancy bit and silence is free, each buffer changes at most once per stretch. Its extra cost is at most that fixed cost times $dB/(bE)$ per slot for the whole system.

## Exact checks

Run [age_many.py](../../scripts/experiments/age_many.py) with Python 3. The script enumerates all initial occupancies and fresh masks for $1\le d\le4$ and all nine pairs from $u,v\in\{1/7,1/2,7/8\}$. It checks the best conditional action in every observation cell, the auxiliary invariant law and the closed form.

A separate physical calculation uses two fair routes and $b=2$. It tracks the mask, occupancies and discharge priority through one probe epoch and $L-1$ ordinary epochs, keeping all 56 possible epoch outputs. It solves the block balance equations in exact arithmetic and counts admissions. A redraw to two live entrances with dead exits on the probe epoch followed by a redraw to all live links and copies for the rest of the block brings every state to the same state. This gives uniqueness and removes startup in the long-horizon limit.

| Probe period $L$ | Redraw probability $1/L^2$ | Stationary policy rate, rounded down |
|---:|---:|---:|
| 2 | $1/4$ | 0.326208379 |
| 4 | $1/16$ | 0.329187191 |
| 8 | $1/64$ | 0.336416061 |
| 16 | $1/256$ | 0.341379641 |
| 32 | $1/1024$ | 0.344191699 |

These are finite-clock policy rates. The upper bound and attainment proof establish optimality in the stated limit.

## Connected nodes

- Uses [When do link ages combine along a route?](age-series.md)
- Enables [Which comparisons survive paid signalling, receipts and short runs?](../oracles/age-robust.md)
- Enables [The queue price near the entrance ceiling](age-log.md)
- Enables [Growing the route pool changes the delay threshold and the cost of using it](age-scale.md)
- Enables [One queue policy beats both held optima below a mean redraw interval](age-joint.md)
- Enables [Independent clocks let queues approach live service](tree-clk.md)
- [Research index](../../INDEX.md)
