import Std

/-!
Aggregate event accounting on two reliable-ACK hop boundaries.
A rejected first-hop reception has still consumed a successful transmission.
There is no duplication, retry eviction, packet creation inside the route,
or simultaneous loss at two nodes. A no-op event can be omitted entirely.
-/
namespace Diamond

structure Ledger where
  offered : Nat := 0
  source : Nat := 0
  relays : Nat := 0
  localLoss : Nat := 0
  relayLoss : Nat := 0
  delivered : Nat := 0
  failed : Nat := 0
  tried : Nat := 0

inductive Event where
  | offer | sourceDrop | send | relayDrop | deliver | fail

def event (x : Ledger) : Event → Ledger
  | .offer => {x with offered := x.offered+1, source := x.source+1}
  | .sourceDrop => {x with offered := x.offered+1, localLoss := x.localLoss+1}
  | .send => if 0 < x.source then
      {x with source := x.source-1, relays := x.relays+1, tried := x.tried+1} else x
  | .relayDrop => if 0 < x.source then
      {x with source := x.source-1, relayLoss := x.relayLoss+1, tried := x.tried+1} else x
  | .deliver => if 0 < x.relays then
      {x with relays := x.relays-1, delivered := x.delivered+1, tried := x.tried+1} else x
  | .fail => if 0 < x.source + x.relays then
      {x with failed := x.failed+1, tried := x.tried+1} else x

def Ok (x : Ledger) : Prop :=
  x.offered = x.delivered + x.localLoss + x.relayLoss + x.source + x.relays ∧
  x.tried = 2*x.delivered + x.failed + x.relayLoss + x.relays

theorem preserve (x : Ledger) (e : Event) (h : Ok x) : Ok (event x e) := by
  cases e <;> simp only [event, Ok] at * <;> (try split) <;> simp_all <;> omega

theorem balance (es : List Event) (x : Ledger) (h : Ok x) :
    Ok (es.foldl event x) := by
  induction es generalizing x with
  | nil => exact h
  | cons e es ih => exact ih _ (preserve x e h)

def cost (x : Ledger) := x.tried + 2*x.source + x.relays
def count (x : Ledger) := x.delivered + x.source + x.relays
def loss (x : Ledger) := x.localLoss + x.relayLoss
def overhead (x : Ledger) := x.failed + x.relayLoss

/-- Hypothetical drain with no more failures or rejections. -/
theorem flush (x : Ledger) (h : Ok x) :
    x.offered = count x + loss x ∧ cost x = 2 * count x + overhead x := by
  unfold Ok at h
  unfold count loss cost overhead
  omega

/-- A mechanism test with no policy assumption. At fixed offered load,
if the fresh policy delivers d extra packets, it can afford fewer than
d times the old overhead per delivery in additional total overhead.
Compare ratios only when delivery denominators are positive. -/
theorem budget (x y : Ledger) (hx : Ok x) (hy : Ok y) (hn : x.offered = y.offered)
    (d : Nat) (gap : loss y = loss x + d) :
    count x = count y + d ∧
    (cost x * count y < cost y * count x ↔
     overhead x * count y < overhead y * count y + overhead y * d) := by
  obtain ⟨nx,tx⟩ := flush x hx
  obtain ⟨ny,ty⟩ := flush y hy
  have he : count x = count y + d := by omega
  refine ⟨he, ?_⟩
  rw [tx, ty, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc,
    Nat.mul_comm (count x) (count y), Nat.add_lt_add_iff_left, he, Nat.mul_add]

/-- Fixed-window counter identity, before the hypothetical drain. -/
theorem window (es : List Event) :
    let x := es.foldl event {}
    x.tried = 2 * x.delivered + x.failed + x.relayLoss + x.relays :=
  (balance es {} (by constructor <;> rfl)).2

end Diamond
