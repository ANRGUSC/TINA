import Std

/-!
For a dated live or dead report, price a selection after an idle gap.
Clear a common denominator in the two charges and the waiting potential.
Q and H are the stay and flip weights of one report bit.
-/
namespace Routing.SpareAge

/-- The local identity for three increments, before the cap.
P = Q - H. U and W are proportional to h q^i and h q^i p^(d-i-2). -/
theorem increments {P Q H U W A B C : Nat} (p : P + H = Q)
    (pos : 0 < Q)
    (a : (Q + H) * A + P * W = (Q + H) * U)
    (b : (Q + H) * B + Q * W = Q * U)
    (c : (Q + H) * C = Q * U + Q * W) :
    Q * A = Q * B + H * C := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Q + H by omega)
  rw [Nat.mul_add (Q + H) (Q * B), Nat.mul_left_comm (Q + H) Q,
      Nat.mul_left_comm (Q + H) Q, Nat.mul_left_comm (Q + H) H]
  have a' := congrArg (fun n => Q * n) a
  have b' := congrArg (fun n => Q * n) b
  have c' := congrArg (fun n => H * n) c
  have p' := congrArg (fun n => Q * (n * W)) p
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm H Q] at a' b' c' p' ⊢
  omega

/-- A finite table, extended constantly at the cap. live and dead are
the two activation prices. wait is the value at a dead report. -/
structure Table (Q H d : Nat) where
  pos : 0 < Q
  live : Nat → Nat
  dead : Nat → Nat
  wait : Nat → Nat
  fresh : live 0 = 0
  rising : ∀ i, live i ≤ live (i+1)
  costly : ∀ i, dead i ≤ dead (i+1)
  flat : ∀ i, d ≤ i → wait i = live i ∧ wait (i+1) = wait i
  balance : ∀ i, (Q + H) * wait i = Q * wait (i+1) + H * live (i+1)
  budget : ∀ i, Q * (dead (i+1) - dead i) =
    Q * (dead (i+2) - dead (i+1)) + H * (live (i+2) - live (i+1))

namespace Table

variable {Q H d : Nat} (t : Table Q H d)

private theorem fromCap (P : Nat → Prop)
    (base : ∀ i, d ≤ i → P i) (step : ∀ i, P (i+1) → P i) (i : Nat) :
    P i := by
  suffices ∀ n j, d ≤ j + n → P j from this d i (by omega)
  intro n
  induction n with
  | zero => exact base
  | succ n ih => exact fun j h => step j (ih (j+1) (by omega))

theorem wait_ge (i : Nat) : t.live i ≤ t.wait i := by
  refine fromCap (d := d) (fun j => t.live j ≤ t.wait j)
    (fun j hj => Nat.le_of_eq (t.flat j hj).1.symm) ?_ i
  intro j ih
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Q + H from Nat.add_pos_left t.pos H)
  rw [t.balance, Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans (t.rising j) ih))
    (Nat.mul_le_mul_left _ (t.rising j))

/-- One more idle epoch can raise wait by at most the increment of dead. -/
theorem diff (i : Nat) : t.wait (i+1) + t.dead i ≤ t.wait i + t.dead (i+1) := by
  refine fromCap (d := d) (fun j => t.wait (j+1) + t.dead j ≤ t.wait j + t.dead (j+1))
    (fun j hj => ?_) ?_ i
  · dsimp only
    rw [(t.flat j hj).2]
    exact Nat.add_le_add_left (t.costly j) _
  intro j ih
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Q + H from Nat.add_pos_left t.pos H)
  have h := Nat.mul_le_mul_left Q ih
  have a := t.balance j
  have b := t.balance (j+1)
  have c := t.budget j
  rw [show j+2 = j+1+1 from rfl] at c
  have d₁ := Nat.mul_le_mul_left Q (t.costly j)
  have d₂ := Nat.mul_le_mul_left Q (t.costly (j+1))
  have d₃ := Nat.mul_le_mul_left H (t.rising (j+1))
  have d₄ := Nat.mul_le_mul_left H (t.costly j)
  simp only [Nat.mul_add, Nat.mul_sub_left_distrib, Nat.add_mul] at h a b c ⊢
  omega

theorem probe (i : Nat) : t.wait i ≤ t.dead i + t.wait 0 := by
  induction i with
  | zero => omega
  | succ i ih => have := t.diff i; omega

def value (x : Bool) (i : Nat) : Nat := if x then t.live i else t.wait i

def charge (x used : Bool) (i : Nat) : Nat :=
  if used then (if x then t.live i else t.dead i) else 0

def nextGap (used : Bool) (i : Nat) : Nat := if used then 0 else i+1

def before (x used : Bool) (i : Nat) : Nat :=
  (Q + H) * t.value x i + (if used && x then H * t.wait 0 else 0)

def after (x used : Bool) (i : Nat) : Nat :=
  (Q + H) * t.charge x used i + Q * t.value x (nextGap used i)
    + H * t.value (!x) (nextGap used i) + (if used && !x then H * t.wait 0 else 0)

/-- Charge plus expected drift pays h V at a live use and at least -h V
at a dead use. Both idle cases have nonnegative drift. -/
theorem step (x used : Bool) (i : Nat) : t.before x used i ≤ t.after x used i := by
  cases x <;> cases used <;>
    simp only [before, after, charge, value, nextGap, Bool.not_true, Bool.not_false,
      Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and, Bool.false_eq_true,
      if_false, if_true, t.fresh, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  · exact Nat.le_of_eq (t.balance i)
  · have h := Nat.mul_le_mul_left (Q + H) (t.probe i)
    rw [Nat.mul_add, Nat.add_mul Q H (t.wait 0)] at h
    omega
  · rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (t.rising i))
      (Nat.mul_le_mul_left _ (Nat.le_trans (t.rising i) (t.wait_ge (i+1))))
  · exact Nat.le_refl _

/-- A reservation keeps a live lane active whenever its gap is below the cap.
A live lane beyond the cap may wait at no loss. -/
theorem tight (x used : Bool) (i : Nat) (safe : used = true → x = true)
    (reserve : x = true → i < d → used = true) :
    t.before x used i = t.after x used i := by
  cases x <;> cases used <;>
    simp only [before, after, charge, value, nextGap, Bool.not_true, Bool.not_false,
      Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and, Bool.false_eq_true,
      if_false, if_true, t.fresh, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  · exact t.balance i
  · contradiction
  · have hi : d ≤ i := Nat.le_of_not_gt (fun h => by cases reserve rfl h)
    have hj := t.flat i hi
    have hk := t.flat (i+1) (by omega)
    rw [Nat.add_mul, ← hk.1, hj.2, hj.1]

end Table

/-- Cleared denominators. B and A weight successful opportunities on live
and dead reports. C is the occupancy surcharge per live selection. -/
theorem compare {A B C L D : Nat} (cheap : A + C ≤ B) :
    (A + C) * (B * L + A * D) + B * (C * D) ≤ B * ((A + C) * L + B * D) := by
  have h : (A + C) * A + B * C ≤ B * B := by
    calc
      _ ≤ B * A + B * C := Nat.add_le_add_right (Nat.mul_le_mul_right _ cheap) _
      _ = B * (A + C) := (Nat.mul_add _ _ _).symm
      _ ≤ B * B := Nat.mul_le_mul_left _ cheap
  rw [Nat.mul_add (A+C), Nat.mul_add B, Nat.mul_left_comm (A+C) B,
    Nat.add_assoc, ← Nat.mul_assoc (A+C) A, ← Nat.mul_assoc B C,
    ← Nat.add_mul, ← Nat.mul_assoc B B]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

end Routing.SpareAge
