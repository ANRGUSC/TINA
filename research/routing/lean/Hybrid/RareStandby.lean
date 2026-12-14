import Sea.Three

/-!
# Standby on a full dead mask

Price each possible redraw date separately on the same all-dead command
sequence. Three successive commands are the choices in the absence of
new live reports. Prices use the original mask weights of total mass 32.
-/

namespace Routing.RareStandby

open Epoch Three

def full (old : A) : State 3 := { old, q := fun _ => true }

/-- Use only the A bit after one epoch, A and B after two, all three
after three. The fourth choice on a repeated dead mask is immaterial. -/
def commands (x y z : A) (m : M) : List A :=
  [x, if m 0 then 0 else y,
   if m 0 then 0 else if m 1 then 1 else z,
   if m 0 then 0 else if m 1 then 1 else if m 2 then 2 else z]

def after (old x y z : A) (m : M) :=
  frozen 3 (full old) m (commands x y z m)

/-- With full queues, paying for a change on the first slot costs the
same as staying and losing the admission. -/
theorem independent (old x y z : A) (m : M) :
    (after old x y z m).loss = (after 0 x y z m).loss := by
  unfold after frozen
  rw [replay_loss (by decide : 2 ≤ 3), replay_loss (by decide : 2 ≤ 3)]
  simp [commands, full, State.loss, extra]

theorem terminal_queues (old x y z : A) (m : M) :
    (after old x y z m).q = fun i => !m i := by
  funext i
  cases h : m i <;> simp [after, frozen, commands, replay, epoch, residue, full, h]

theorem terminal_live (old x y z : A) (m : M) (hm : 0 < pop m) :
    m (after old x y z m).old = true := by
  obtain ⟨i, hi⟩ := (pop_pos m).mp hm
  change m (if m 0 then 0 else if m 1 then 1 else if m 2 then 2 else z) = true
  split
  · assumption
  split
  · assumption
  split
  · assumption
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> contradiction

/-- Ignore the installed route on a full dead mask. Every word then
reaches the same state, even for a continuation depending on the mask. -/
def mark (m : M) (s : State 3) : M × Option A :=
  (s.q, if pop m = 0 then none else some s.old)

theorem common (old x y z : A) (m : M) :
    mark m (after old x y z m) = ((fun i => !m i),
      if pop m = 0 then none else some (if m 0 then 0 else if m 1 then 1 else 2)) := by
  unfold mark
  rw [terminal_queues]
  by_cases dead : pop m = 0
  · simp [dead]
  rw [if_neg dead, if_neg dead]
  congr 2
  change (if m 0 then 0 else if m 1 then 1 else if m 2 then 2 else z) = _
  by_cases a : m 0 = true
  · simp [a]
  by_cases b : m 1 = true
  · simp [b]
  have c : m 2 = true := by
    obtain ⟨i,hi⟩ := (pop_pos m).mp (by omega)
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> first | contradiction | assumption
  simp [c]

def centered (x y z : A) (m : M) : Nat :=
  if pop m = 0 then 0 else (after 0 x y z m).loss

/-- Reconstruct the uncentered physical loss on all twelve slots. -/
theorem physical (old x y z : A) (m : M) :
    (run (full old) (expand 3 ((commands x y z m).map fun i => ⟨i,m⟩))).loss =
      4 * base m + centered x y z m := by
  rw [run_expand (by decide : 2 ≤ 3)]
  change (after old x y z m).loss = _
  rw [independent]
  by_cases hm : pop m = 0
  · have dead : m = fun _ => false := by
      funext i
      cases h : m i
      · rfl
      · have := (pop_pos m).mpr ⟨i,h⟩
        omega
    subst m
    have bal := (frozen_empty (by decide : 2 ≤ 3) (full 0)
      (commands x y z (fun _ => false))).1
    change (after 0 x y z (fun _ => false)).loss +
      pop (after 0 x y z (fun _ => false)).q = _ at bal
    rw [terminal_queues] at bal
    simp [centered, base, full, State.loss, commands] at bal ⊢
    omega
  · simp [base, centered, hm]

def price (x y z : A) := law.total (centered x y z)

def table : List Nat :=
  let lanes : List A := [0,1,2]
  lanes.flatMap fun x => lanes.flatMap fun y => lanes.map (price x y)

set_option maxHeartbeats 4000000 in
theorem prices : table =
    [136,136,121,106,106,91,116,116,96,
     152,152,137,112,112,97,132,132,112,
     152,152,137,122,122,107,122,122,102] := by decide +kernel

def h (x y : A) : Int :=
  if y = 2 then (if x = 1 then -11 else if x = 2 then -6 else 0) else 0

theorem range_h : ∀ x y : A, -11 ≤ h x y ∧ h x y ≤ 0 := by decide

set_option maxHeartbeats 4000000 in
/-- A non-C last letter incurs at least four units of slack. -/
theorem edge : ∀ x y z : A,
    h y z - h x y + 4 * (if z = 2 then 0 else 1) ≤
      (price x y z : Int) - 102 := by decide +kernel

def total : A → A → List A → Int
  | _, _, [] => 0
  | x, y, z :: w => (price x y z : Int) + total y z w

def finish : A → A → List A → A × A
  | x, y, [] => (x,y)
  | _, y, z :: w => finish y z w

def misses (w : List A) := w.countP (fun z => decide (z ≠ 2))

theorem telescope (x y : A) (w : List A) :
    102 * (w.length : Int) + h (finish x y w).1 (finish x y w).2 +
      4 * (misses w : Int) ≤ total x y w + h x y := by
  induction w generalizing x y with
  | nil => simp [finish, total, misses]
  | cons z w ih =>
    have k := ih y z
    have g := edge x y z
    simp only [finish, total, List.length_cons, misses, List.countP_cons] at k ⊢
    by_cases hz : z = 2 <;> simp [hz] at k g ⊢ <;> omega

theorem arbitrary (x y : A) (w : List A) :
    102 * (w.length : Int) + 4 * (misses w : Int) ≤ total x y w + 11 := by
  have := telescope x y w
  have := range_h x y
  have := range_h (finish x y w).1 (finish x y w).2
  omega

theorem cycle (x y : A) (w : List A) (closed : finish x y w = (x,y)) :
    102 * (w.length : Int) + 4 * (misses w : Int) ≤ total x y w := by
  have k := telescope x y w
  rw [closed] at k
  dsimp only at k
  omega

theorem only_C (x y : A) (w : List A) (closed : finish x y w = (x,y))
    (eq : total x y w = 102 * (w.length : Int)) : w = List.replicate w.length 2 := by
  have bound := cycle x y w closed
  have zero : misses w = 0 := by omega
  apply List.eq_replicate_of_mem
  intro z hz
  have := List.countP_eq_zero.mp zero z hz
  simpa using this

theorem all_C (n : Nat) :
    finish 2 2 (List.replicate n 2) = (2,2) ∧
      total 2 2 (List.replicate n 2) = 102 * (n : Int) := by
  induction n with
  | zero => simp [total, finish]
  | succ n ih =>
    rw [List.replicate_succ, total, finish, ih.1, ih.2, show price 2 2 2 = 102 by decide]
    exact ⟨rfl, by omega⟩

/-- The order of weights is enough. They can be cleared geometric masses. -/
def decreasing : Nat → List (A × Nat) → Prop
  | _, [] => True
  | b, (_,k) :: w => k ≤ b ∧ decreasing k w

def weighted : A → A → List (A × Nat) → Int
  | _, _, [] => 0
  | x, y, (z,k) :: w => k * (price x y z : Int) + weighted y z w

theorem weighted_bound (x y : A) (b : Nat) (w : List (A × Nat)) (ord : decreasing b w) :
    102 * ((w.map Prod.snd).sum : Int) ≤ weighted x y w + (b : Int) * (11 + h x y) := by
  have pos : 0 ≤ 11 + h x y := by
    have := range_h x y
    omega
  induction w generalizing x y b with
  | nil => simpa [weighted] using Int.mul_nonneg (Int.ofNat_nonneg b) pos
  | cons a w ih =>
    obtain ⟨z,k⟩ := a
    obtain ⟨le,tail⟩ := ord
    have py : 0 ≤ 11 + h y z := by
      have := range_h y z
      omega
    have sub := ih y z k tail py
    have e : 102 + (11 + h y z) ≤ (price x y z : Int) + (11 + h x y) := by
      have := edge x y z
      split at this <;> omega
    have scaled := Int.mul_le_mul_of_nonneg_left e (Int.ofNat_nonneg k)
    have shift := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr le) pos
    rw [Int.mul_add (k : Int) 102, Int.mul_add (k : Int) (price x y z : Int),
        Int.mul_comm (k : Int) 102] at scaled
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, weighted]
    omega

end Routing.RareStandby
