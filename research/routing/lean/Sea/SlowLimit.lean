import Sea.Three

/-!
# One or two epochs of delay on the third report

Lanes 0 and 1 are the fast pair. All expectations have denominator
32, except when conditioning on the fast pair where we keep the raw
mass of the two possible masks. Each hold replays three packet slots.
-/
namespace Routing.SlowLimit

open Epoch Three

abbrev Step := State 3 → Event 3 → State 3

private theorem compress : (block 3 : Step) = epoch 3 := by
  funext s e
  exact block_eq_epoch (by decide) s e

def fast (m : M) : Bool := m 0 || m 1

/-- Keep a fast working lane, then prefer 0, then 1, else take 2.
The command uses only the fast pair of the new mask. -/
def route (i : A) (m : M) : A :=
  if i = 0 ∧ m 0 then 0 else if i = 1 ∧ m 1 then 1
  else if m 0 then 0 else if m 1 then 1 else 2

theorem dated : ∀ (i : A) (a b c d : Bool),
    route i (bits a b c) = route i (bits a b d) := by decide

def settle (step : Step) (q : M) (i : A) (m : M) :=
  step (step {old := i, q := q} ⟨i,m⟩) ⟨route i m,m⟩

def carried (m q : M) := (fast m && q 2).toNat

def Ordinary (step : Step) (q : M) (i : A) : Prop :=
  (i = 2 ∨ q i = false) →
  law.total (fun m => (settle step q i m).loss) =
      6 + (if i = 2 then 55 + 32*(q 2).toNat else 43 + (q 2).toNat) ∧
  law.total (fun m => carried m (settle step q i m).q) =
      (if i = 2 ∨ q 2 then 15 else 0)

instance (step : Step) (q : M) (i : A) : Decidable (Ordinary step q i) := by
  unfold Ordinary
  infer_instance

set_option maxHeartbeats 2800000 in
private theorem fresh : ∀ (a b c : Bool) (i : A),
    Ordinary (epoch 3) (bits a b c) i := by decide

/-- The two dead epochs have raw baseline numerator six. A blind
stay on 2 can create a fresh resident even when 2 started empty. -/
theorem ordinary (q : M) (i : A) : Ordinary (block 3) q i := by
  rw [compress]
  have h := fresh (q 0) (q 1) (q 2) i
  rw [eta] at h
  exact h

theorem startup :
    law.total (fun m => (block 3 (start 0) ⟨route 0 m,m⟩).loss) = 3 + 14 ∧
    law.total (fun m => carried m (block 3 (start 0) ⟨route 0 m,m⟩).q) = 0 := by
  rw [compress]
  decide

/-- Two commands followed by settling on a full report. On the dead
mask add back the final population. The result has a fixed additive
offset of 12 over the centered charge after filling every vacancy. -/
def price (step : Step) (q : M) (i x y : A) (m : M) :=
  let s := step (step {old := i, q := q} ⟨x,m⟩) ⟨y,m⟩
  let j := if m y then y else route y m
  let t := step s ⟨j,m⟩
  t.loss + if pop m = 0 then pop t.q else 0

def response (step : Step) (q : M) (x y : A) (a b : Bool) :=
  let u := bits a b false
  let v := bits a b true
  law.weight u * price step q x x y u + law.weight v * price step q x x y v

def Compare (step : Step) (q : M) (x y : A) (a b : Bool) : Prop :=
  let u := bits a b false
  let j := route x u
  let best := response step q x j a b
  let alt := response step q x y a b
  if y = j ∨ (a ∧ b ∧ x = 2 ∧ y ≠ 2) then best = alt
  else best + law.weight u + law.weight (bits a b true) ≤ alt

instance (step : Step) (q : M) (x y : A) (a b : Bool) :
    Decidable (Compare step q x y a b) := by
  unfold Compare
  infer_instance

set_option maxHeartbeats 10000000 in
private theorem conditional : ∀ (d e f : Bool) (x y : A) (a b : Bool),
    Compare (epoch 3) (bits d e f) x y a b := by decide

/-- At a changed pair only two masks are possible and the command
must be common to them. Every nonsymmetric alternative loses at
least one additional offer on average before continuation. -/
theorem partialResponse (q : M) (x y : A) (a b : Bool) :
    Compare (block 3) q x y a b := by
  rw [compress]
  have h := conditional (q 0) (q 1) (q 2) x y a b
  rw [eta] at h
  exact h

def oldLive (step : Step) (z q : M) (i : A) :=
  law.total (fun m =>
    let j := if m 0 = z 0 ∧ m 1 = z 1 then i else route i m
    price step q i i j m)

def Checked (step : Step) (z q : M) (i : A) : Prop :=
  z i = true → (∀ j, q j = true → z j = false) →
  oldLive step z q i = 12 + pop q +
    (if i ≠ 2 then 42 else if fast z then 68 - law.weight z else 53)

instance (step : Step) (z q : M) (i : A) : Decidable (Checked step z q i) := by
  unfold Checked
  infer_instance

set_option maxHeartbeats 8000000 in
private theorem liveCheck : ∀ (a b c d e f : Bool) (i : A),
    Checked (epoch 3) (bits a b c) (bits d e f) i := by decide

theorem stable (z q : M) (i : A) : Checked (block 3) z q i := by
  rw [compress]
  have h := liveCheck (z 0) (z 1) (z 2) (q 0) (q 1) (q 2) i
  rw [eta, eta] at h
  exact h

def deadCost (step : Step) (i x y : A) :=
  law.total (fun m =>
    price step (fun _ => true) i x (if fast m then route x m else y) m) - 12

def bias (x : A) := if x = 2 then 0 else 11

set_option maxHeartbeats 2600000 in
theorem deadTable : ∀ i x y : A,
    deadCost (block 3) i x y =
      (if x = 2 then (if y = 2 then 87 else 107) else (if y = 2 then 76 else 91)) := by
  rw [compress]
  decide

theorem adjacent (i x y : A) :
    87 + bias y ≤ deadCost (block 3) i x y + bias x := by
  rw [deadTable]
  unfold bias
  split <;> split <;> omega

def dates (i f : Nat → A) : Nat → Nat
  | 0 => 0
  | n+1 => dates i f n + deadCost (block 3) (i n) (f n) (f (n+1))

/-- Even after allowing any installed lane at each date, the
advantage over always waiting on 2 is bounded independently of n. -/
theorem overlap (i f : Nat → A) (n : Nat) :
    87*n + bias (f n) ≤ dates i f n + bias (f 0) := by
  induction n with
  | zero => simp [dates]
  | succ n ih =>
    have h := adjacent (i n) (f n) (f (n+1))
    rw [dates, Nat.mul_succ]
    omega

end Routing.SlowLimit
