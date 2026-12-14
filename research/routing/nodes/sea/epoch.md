---
id: "sea-epoch"
title: "What one held relay command costs"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-epochs"]
enables: ["oracle-epochs", "sea-lanes", "sea-three", "proof-epoch-memory", "proof-efficiency", "proof-pooled-floor", "hybrid-standby", "anchor-rate", "direct-held-support", "sea-rate-general", "proof-held-rate", "sea-price-probe", "proof-rate-frozen", "proof-fixed-early", "proof-fixed-rate", "proof-queue-support"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Epoch.lean", "theorems": ["Routing.Epoch.pop_le", "Routing.Epoch.pop_zero", "Routing.Epoch.pop_fill", "Routing.Epoch.charge_lower", "Routing.Epoch.charge_empty", "Routing.Epoch.slot_loss", "Routing.Epoch.slot_loss_le", "Routing.Epoch.pop_split", "Routing.Epoch.slot_balance", "Routing.Epoch.run_balance", "Routing.Epoch.recovered_counts", "Routing.Epoch.block_succ", "Routing.Epoch.block_eq_epoch", "Routing.Epoch.block_loss", "Routing.Epoch.epoch_loss", "Routing.Epoch.expand_length", "Routing.Epoch.run_expand", "Routing.Epoch.replay_counts", "Routing.Epoch.replay_loss", "Routing.Epoch.run_held_lower", "Routing.Epoch.weighted_lower", "Routing.Epoch.frozen_cons", "Routing.Epoch.frozen_empty", "Routing.Epoch.pop_pos", "Routing.Epoch.frozen_lower", "Routing.Epoch.frozen_attained"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# What one held relay command costs

**Selecting a blocked exit costs at least $L-1$ offers. A packet left there by an earlier command raises the cost to $L$, even if the sender pays to change routes.** A live exit can also lose the first offer when its relay is full. The order of admission and service determines that loss.

[Epoch.lean](../../lean/Sea/Epoch.lean) proves an exact reduction from slot replay to one update per held command for any number of parallel relays, any incoming queues and any finite horizon. The [three-relay experiment](../direct/relay-hold.md) is the case of three lanes and two commands of length three.

## One command

Each relay stores one packet. Let $q$ be the occupied set, $b$ the installed route, $i$ the requested route and $X$ the live exits throughout an epoch of $L\ge2$ slots. A change consumes the first offer and installs $i$. Otherwise each offer makes one successful first hop, even when the relay rejects it. After admission every occupied relay tries its exit once, including during setup. A failed exit keeps its resident.

The new installed route is $i$ and the terminal set is $q'=(q\cup\{i\})\setminus X$. At least one offer reaches $i$ after any installation. All live relays clear on every slot. All blocked relays keep their packets, and from slot two onward the occupied set after service is exactly $q'$.

| Requested relay on entry | Stay | Change |
|---|---:|---:|
| Empty, live | $0$ | $1$ |
| Full, live | $1$ | $1$ |
| Empty, blocked | $L-1$ | $L-1$ |
| Full, blocked | $L$ | $L$ |

Entries count lost offers. Staying at a full live relay causes a rejection before its resident departs. Changing to that relay instead loses the setup offer, during which the resident departs. When every exit is blocked, $d+|q'|=L+|q|$ for the epoch loss $d$.

For exact attempt counts let $a=\mathbf1_{b\ne i}$ and $r$ be the occupied set after the first service. For a change $r=q\setminus X$, and for a stay $r=q'$. The failed exit attempts $f$, deliveries $y$ before recovery and data attempts $t$ are

$$
f=|r|+(L-1)|q'|,\qquad
y=|q|+L-d-|q'|,\qquad
t=L-a+y+f.
$$

The proof of `block_eq_epoch` computes the first two slots, then uses the fixed occupied set for every further slot. It equates all counters and the terminal state. The requirement $L\ge2$ matters. Changing to an empty blocked relay in a single slot leaves it empty.

## An arbitrary sequence of commands

Start from any boundary state and carry its installed route and queues forward. Let $B$ count commands selecting a blocked exit, $H$ those selecting a full relay on entry, and $J$ changes to an empty live relay. The exact additional loss is

$$
D=(L-1)B+H+J.
$$

The proof `run_expand` replaces the entire slot sequence with the epoch updates. Then `replay_loss` sums the table. In particular $D\ge (L-1)B$ on each trace, with equality exactly when $H=J=0$. The inequality survives any nonnegative weighting, including restriction to an observed history. The theorem `weighted_lower` uses integer masses, so rational weights may first be scaled to integers. A controller may use any information to produce the commands. This bound alone imposes no causality check.

For empty initial queues, recover all residents once at the end. With $S$ setup losses, $R$ rejections, $F$ failed exits, $Y$ deliveries and $T$ attempts over $E$ epochs, `replay_counts` gives

$$
Y+S+R=LE,\qquad T=2Y+R+F.
$$

The underlying slot identities also hold for commands that change every slot. The formal state counts packets by occupied relay and does not distinguish packet labels.

## When the mask stays fixed

For $E\ge1$, $n$ relays and empty initial queues, suppose $X$ is known before the first command. The minimum over all held sequences is

$$
\begin{cases}
0 & b\in X,\\
1 & b\notin X,\ X\ne\varnothing,\\
LE-\min(n,E) & X=\varnothing.
\end{cases}
$$

Stay on a live initial route or change to a live one and keep it. If the initial route is blocked, either first action loses at least one offer. With all exits blocked the storage identity telescopes, and at most one new buffer fills per epoch. Selecting an empty relay whenever possible fills exactly $\min(n,E)$ buffers. These lower and attaining statements are `frozen_lower` and `frozen_attained`. At persistence one, monitoring long enough to receive each exit bit supplies precisely the needed initial information.

## Connected nodes

- Uses [What survives a third relay epoch?](../../anchors/epochs.md)
- Enables [Nine-offer checks of report memory and queue rules](../oracles/epoch-oracle.md)
- Enables [When long holds favor queue observations on parallel relays](lanes.md)
- Enables [How much a held controller loses when a mask is redrawn](three.md)
- Enables [A finite controller can need arbitrarily old reports](../proofs/epoch-memory.md)
- Enables [More deliveries with fewer attempts per delivery](../proofs/efficiency.md)
- Enables [Five halves is sharp only with at most one delivery](../proofs/floor.md)
- Enables [Why waiting on C minimizes the mean cost of leaving a dead mask](../hybrid/standby.md)
- Enables [When can a private coin save attempts?](../../anchors/rate.md)
- Enables [How much an extra held delivery costs](../direct/held-support.md)
- Enables [A limiting delivery and transmission region on finite networks](rate-general.md)
- Enables [The least pooled cost of a held route at a delivery floor](../proofs/held-rate.md)
- Enables [What the next queue test does to a price bound](price-probe.md)
- Enables [Exact attempt costs at every frozen delivery floor](../proofs/rate-frozen.md)
- Enables [A single queue policy wins through 85 percent copying](../proofs/fixed-early.md)
- Enables [A higher delivery floor can reverse the winner at fixed persistence](../proofs/fixed-rate.md)
- Enables [How to price queue histories using the full mask posterior](../proofs/queue-support.md)
- [Research index](../../INDEX.md)
