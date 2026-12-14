import Sea.Recency

/-!
# Tail rejection is distinct from installation loss

The masks are stationary. A queue rejection needs the preceding mask to
be completely dead. A held action pays at least one rejection every
time its exit is blocked, even with a change of route.
-/
namespace Routing.TailDrops
open Epoch Three Recency

def dead (x : M) := if pop x = 0 then 1 else 0
def reject (h : Memory) := if h.old = pick h then (h.q h.old).toNat else 0

private theorem full_check : ∀ i : A, ∀ o : Order, ∀ a b c : Bool,
    0 < reject ⟨i, bits a b c, o⟩ → a = true ∧ b = true ∧ c = true := by decide

theorem only_full (h : Memory) (e : 0 < reject h) : ∀ i, h.q i = true := by
  have b := full_check h.old h.order (h.q 0) (h.q 1) (h.q 2)
  rw [eta] at b
  obtain ⟨h₀, h₁, h₂⟩ := b e
  intro i
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> assumption

theorem local_bound (h : Memory) (x : M) : reject (step h x) ≤ dead x := by
  by_cases z : pop x = 0
  · unfold reject
    simp only [dead, z, if_true]
    split
    · exact Bool.toNat_le _
    · decide
  · obtain ⟨i,hi⟩ := (pop_pos x).mp (Nat.pos_of_ne_zero z)
    by_cases e : 0 < reject (step h x)
    · have := only_full _ e i
      simp [step, slot, hi] at this
    · omega

def runJ : Memory → List M → Nat
  | _, [] => 0
  | h, x::xs => reject h + runJ (step h x) xs

theorem path_upper (h : Memory) (xs : List M) :
    runJ h xs ≤ reject h + (xs.dropLast.map dead).sum := by
  induction xs generalizing h with
  | nil => simp [runJ]
  | cons x xs ih =>
    cases xs with
    | nil => simp [runJ]
    | cons y ys =>
      rw [runJ]
      have h₁ := ih (step h x)
      have h₂ := local_bound h x
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y ys),
        List.map_cons, List.sum_cons]
      omega

theorem held_bound (s : State 3) (i : A) (x : M) :
    s.rejected + (!x i).toNat ≤ (block 3 s ⟨i,x⟩).rejected := by
  rw [block_eq_epoch (by decide)]
  have d := charge_lower 3 s.q s.old i x
  simp only [epoch, toll]
  split <;> omega

def other (i : A) (x : M) := if pop x = 0 then 0 else (!x i).toNat

theorem split (i : A) (x : M) : (!x i).toNat = dead x + other i x := by
  by_cases z : pop x = 0
  · have e : x i = false := by
      cases h : x i
      · rfl
      · have := (pop_pos x).mpr ⟨i,h⟩
        omega
    simp [dead, other, z, e]
  · simp [dead, other, z]

theorem dead_weight : law.total dead = 1 := by decide
theorem other_weight : ∀ i : A, law.total (other i) = 15 := by decide

/-- Divide both sides by 32(c+r). There are at most 3E−1 positions
with a preceding mask, and E held choices. -/
theorem strict (E c r : Nat) (he : 0 < E) (h : 15*c ≤ 13*(c+r)) (hw : 0 < c+r) :
    (3*E-1)*(c+r) < E*((c+r)+15*r) := by
  have lower : 3*(c+r) ≤ (c+r)+15*r := by omega
  calc
    _ < 3*E*(c+r) := Nat.mul_lt_mul_of_pos_right (by omega) hw
    _ = E*(3*(c+r)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ lower

end Routing.TailDrops
