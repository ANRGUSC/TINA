import Hybrid.Estimator

/-!
What can restart a held queue? This is a single link after physical recovery.
There are no arrivals, the destination backlog is zero, and the pressure
penalty is twice the ETX estimate. E is measured in tenths. Probing is an
optional *extra* observation outside data traffic. It is not free energy.
-/
namespace Routing.Estimator

def Closed (q e : Nat) : Prop := 10*q ≤ 2*e

/-- With no external input a successful data transmission supplies a sample,
and a held queue receives no sample at all. -/
def quiet : Nat → Nat → Nat → Nat × Nat
  | 0, q, e => (q,e)
  | n+1, q, e => if 10*q ≤ 2*e then quiet n q e else quiet n (q-1) (smooth e 10)

theorem hold_forever (q e n : Nat) (h : Closed q e) : quiet n q e = (q,e) := by
  unfold Closed at h
  induction n with
  | zero => rfl
  | succ n ih => rw [quiet, if_pos h, ih]

/-- Only successful samples from outside the held queue. Hold occupancy
fixed until it is eligible to send. -/
def sampled : Nat → Nat → Nat
  | 0, e => e
  | n+1, e => sampled n (smooth e 10)

/-- Rounding down in tenths decreases the estimate by at least one tick
per perfect sample while it is above 10. -/
theorem sampled_bounds (e n : Nat) (he : 10 ≤ e) :
    10 ≤ sampled n e ∧ sampled n e ≤ max 10 (e-n) := by
  induction n generalizing e with
  | zero => simp only [sampled]; omega
  | succ n ih =>
    rw [sampled]
    have h := ih (smooth e 10) (by unfold smooth; omega)
    unfold smooth at *
    omega

theorem eventual_eligibility (q e : Nat) (he : 10 ≤ e) :
    (∃ n, n ≤ e-10 ∧ ¬Closed q (sampled n e)) ↔ 3 ≤ q := by
  constructor
  · rintro ⟨n,_,openGate⟩
    have h := sampled_bounds e n he
    unfold Closed at *
    omega
  · intro h
    have hb := sampled_bounds e (e-10) he
    refine ⟨e-10, Nat.le_refl _, ?_⟩
    unfold Closed
    omega

/-- With an already perfect estimate, the positive-weight rule will not
empty a finite stream. Two are still resident if at least two were offered. -/
theorem residue (q n : Nat) : quiet n q 10 = (max (min q 2) (q-n), 10) := by
  induction n generalizing q with
  | zero => simp [quiet]; omega
  | succ n ih =>
    rw [quiet]
    split
    · rw [ih]
      congr 1
      omega
    · change quiet n (q-1) 10 = _
      rw [ih]
      congr 1
      omega

end Routing.Estimator
