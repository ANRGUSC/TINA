import Sea.Three

/-!
# Attempts per delivery when the copy probability stays fixed

All masses and expected counts have common denominators cleared.
The held inequalities use three-slot packet transitions. For a queue
program each fixed policy tree produces a quadratic inequality in the
two interpolation weights. The calculator supplies its three bounds.
-/

namespace Routing.FixedRate

open Epoch Three

/-- The two cross terms can cover each other. A single fixed action
tree must be used in both terms of the middle inequality. -/
theorem quadratic (p r A B C D U V X Y : Nat)
    (first : A ≤ U) (middle : B + C ≤ V + X) (last : D ≤ Y) :
    p*(p*A + r*B) + r*(p*C + r*D) ≤
      p*(p*U + r*V) + r*(p*X + r*Y) := by
  have a := Nat.mul_le_mul_left (p*p) first
  have b := Nat.mul_le_mul_left (p*r) middle
  have c := Nat.mul_le_mul_left (r*r) last
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at a b c ⊢
  omega

def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum f n + f n

/-- Debits and credits are the two sides of a supported inequality,
averaged over pre-epoch histories with no state reset. -/
theorem accumulate (n : Nat) (debit credit H : Nat → Nat)
    (step : ∀ t, t < n → debit t + H t ≤ credit t + H (t+1)) :
    sum debit n + H 0 ≤ sum credit n + H n := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have b := ih (fun t ht => step t (by omega))
    have a := step n (Nat.lt_succ_self _)
    rw [sum, sum]
    omega

def admittedCount (s : State 3) := 3 - s.loss
def overhead (s : State 3) := s.rejected + s.failed
def residents (s : State 3) := pop s.q
def dead (z : M) := if pop z = 0 then 1 else 0

/-- The first condition is for copies, the second combines the two
cross terms, the third is for redraws. Each fresh average has mass 32. -/
def Checked (q z : M) (next : M → State 3) : Prop :=
  let y := fun x => admittedCount (next x)
  let a := fun x => overhead (next x)
  let k := fun x => residents (next x)
  pop q ≤ k z ∧
  32*(y z + (6+2)*pop q + 2*dead z) ≤ 32*(a z + 2*k z) + 6*law.total k ∧
  law.total y + 2*32*pop q + 16 ≤ law.total a + 2*law.total k

instance (q z : M) (next : M → State 3) : Decidable (Checked q z next) := by
  unfold Checked
  infer_instance

set_option maxHeartbeats 6000000 in
private theorem heldRows : ∀ a b c d e f : Bool, ∀ i j : A,
    let q := bits a b c
    let z := bits d e f
    (∀ k, q k = true → z k = false) →
      Checked q z (fun x => epoch 3 {old := i, q := q} ⟨j,x⟩) := by decide

theorem rows (q z : M) (i j : A) (clear : ∀ k, q k = true → z k = false) :
    Checked q z (fun x => block 3 {old := i, q := q} ⟨j,x⟩) := by
  have h := heldRows (q 0) (q 1) (q 2) (z 0) (z 1) (z 2) i j
  rw [eta, eta] at h
  simp only [block_eq_epoch (by decide : 2 ≤ 3)]
  exact h clear

def mix (p r : Nat) (z : M) (f : M → Nat) := p*(32*f z) + r*law.total f

/-- Copy and redraw masses p,r may be arbitrary natural numbers.
After division the potential coefficient is 6 - 4r/(p+r). -/
theorem held (q z : M) (i j : A) (p r : Nat) (clear : ∀ k, q k = true → z k = false) :
    let next := fun x => block 3 {old := i, q := q} ⟨j,x⟩
    r * mix p r z (fun x => admittedCount (next x)) +
       (6*p + 2*r)*(p+r)*32*pop q + 2*32*p*r*dead z + 16*r*r ≤
    r * mix p r z (fun x => overhead (next x)) +
       (6*p + 2*r)*mix p r z (fun x => residents (next x)) := by
  obtain ⟨h₀,h₁,h₂⟩ := rows q z i j clear
  have a := Nat.mul_le_mul_left (6*32*p*p) h₀
  have b := Nat.mul_le_mul_left (p*r) h₁
  have c := Nat.mul_le_mul_left (r*r) h₂
  simp only [mix, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm,
    Nat.mul_comm] at a b c ⊢
  omega

/-- One unit of expected overhead per admission, plus a positive
stationary charge. The error allows a bounded terminal potential. -/
theorem held_ratio (y a t n err : Nat) (size : y ≤ 3*n)
    (ledger : t = 2*y + a) (bound : 16*y + n ≤ 16*a + err) :
    145*y ≤ 48*t + 3*err := by omega

/-- Use the raised support slope above half rate. The floor is u/v,
the price premium is b/d and H is the scaled number of offers. -/
theorem queue_ratio (y t H u v b d err : Nat) (floor : u*H ≤ v*y)
    (support : (6*d + 2*b)*y ≤ 2*d*t + b*H + err) :
    (6*d + 2*b)*u*y ≤ 2*d*u*t + b*v*y + u*err := by
  have a := Nat.mul_le_mul_left b floor
  have c := Nat.mul_le_mul_left u support
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at a c ⊢
  omega

end Routing.FixedRate
