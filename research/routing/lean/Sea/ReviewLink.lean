import Sea.Review
import Sea.Reconfigure

/-!
# Consistency of multi-review stages with the actual channel tree

Clear denominators once. At age d with a fixed delay, successive reports
are L steps apart. The stage weights are exactly twice their physical
weights. The stage charge is 2(s+f) times the integer numerator for the
held service window on the full channel tree. No assumption about
independence of the first-window cost and next report is needed.
-/

namespace Review

open Forecast

variable {s f : Nat}

theorem physical_transition (hs : f ≤ s) (d Q L : Nat) :
    let x := block (s+f) (s-f) d Q L
    x.flip = 2 * wrong s f L ∧ x.stay = 2 * right s f L := by
  have := wrong_formula s f L hs
  have := parity_total s f L
  simp only [block, Stage.stay]
  omega

theorem physical_gain (s f d L : Nat) :
    (s+f) * Reconfigure.gain s f d L = (s-f)^d * geom (s+f) (s-f) L := by
  induction L with
  | zero => simp [Reconfigure.gain, Reconfigure.series, geom]
  | succ L ih =>
    have one : geom (s+f) (s-f) 1 = s+f := by simp [geom]
    rw [Reconfigure.gain_succ, Nat.mul_add, ih, geom_add, one, Nat.pow_one,
      Nat.mul_add, Nat.pow_add]
    ac_rfl

private theorem physical_mass (s f d L : Nat) (hl : 0 < L) :
    (s+f) * Reconfigure.mass s f d L = (s+f)^d * (s+f)^L := by
  unfold Reconfigure.mass Reconfigure.horizon
  rw [← Nat.pow_succ', ← Nat.pow_add, show (d+(L-1)).succ = d+L by omega]

theorem physical_price (hs : f ≤ s) (d Q L : Nat) (hl : 0 < L) :
    let x := block (s+f) (s-f) d Q L
    x.base = (2*(s+f)) * (Q * Reconfigure.base s f d L) ∧
    x.gain = (2*(s+f)) * (Q * Reconfigure.gain s f d L) := by
  dsimp only
  have hg : (block (s+f) (s-f) d Q L).gain =
      (2*(s+f)) * (Q * Reconfigure.gain s f d L) := by
    simp only [block]
    rw [show 2 * (s+f) * (Q * Reconfigure.gain s f d L) =
      2 * Q * ((s+f) * Reconfigure.gain s f d L) by ac_rfl, physical_gain]
    ac_rfl
  refine ⟨?_, hg⟩
  have hr : s-f ≤ s+f := by omega
  have h := complementary hr d Q L
  have eq : Q * (s+f)^d * L * (2 * (s+f)^L) =
      2 * (s+f) * Q * (2 * Reconfigure.base s f d L + Reconfigure.gain s f d L) := by
    rw [Reconfigure.service_balance hs, show 2*(s+f)*Q*(L*Reconfigure.mass s f d L) =
      2*Q*L*((s+f)*Reconfigure.mass s f d L) by ac_rfl, physical_mass _ _ _ _ hl]
    ac_rfl
  rw [hg, block_weight hr, eq, Nat.mul_add (2*(s+f)*Q), Nat.mul_left_comm _ 2,
      Nat.mul_assoc (2*(s+f)) Q, Nat.mul_assoc (2*(s+f)) Q] at h
  omega

theorem physical_charge (hs : f ≤ s) (d C Q L : Nat) (hl : 0 < L)
    (h : History) (old a : Bool) :
    charge (C*(s+f)^d) (block (s+f) (s-f) d Q L) old h.now a =
      (2*(s+f)) * Reconfigure.cost s f d L C Q h old a := by
  have hr : s-f ≤ s+f := by omega
  have price := physical_price hs d Q L hl
  have fee : C*(s+f)^d * (2 * (s+f)^L) = 2*(s+f)*(C * Reconfigure.mass s f d L) := by
    rw [show 2*(s+f)*(C * Reconfigure.mass s f d L) =
      2*C*((s+f) * Reconfigure.mass s f d L) by ac_rfl, physical_mass _ _ _ _ hl]
    ac_rfl
  rw [charge, price.1, price.2, block_weight hr, fee, Reconfigure.cost_exact _ _ _ _ _ _ hs,
      Nat.mul_add, Nat.mul_add]
  split <;> split <;> simp [Nat.mul_add]

end Review
