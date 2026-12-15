import Std

/-!
# Numerical certificate for a finite simultaneous separation

The written proof supplies the inventory, queue-policy and opportunity
inequalities. All rates here may use a common positive denominator n.
-/
namespace Routing.AgeJoint
set_option exponentiation.threshold 512

def report : Nat := 511 ^ 448
def mass : Nat := 512 ^ 448

/-- L plus the terminal correction is below 0.69125. -/
theorem baseline :
    100000 * (15 * mass + 17 * report) * 524288 +
      100000 * 640 * (32 * mass) < 69125 * (32 * mass) * 524288 := by
  decide

/-- The upper rate U is below 0.827. Chebyshev gives a rate above
0.815 using a reported working path not used since the report date. -/
theorem service :
    1000 * (45 * mass + 19 * report) < 827 * (64 * mass) ∧
    1000 * (45 * mass + 19 * report) * (4 * 153^2 - 1275) >
      815 * (64 * mass) * (4 * 153^2) := by
  decide

/-- Numerator of the probability of fewer than five traps out of 22. -/
def low : Nat := 17^22 + 22*15*17^21 + 231*15^2*17^20 +
    1540*15^3*17^19 + 7315*15^4*17^18

/-- Budget 5, monitor 22, scan allowance 12 epochs. -/
theorem queue :
    let den := 32^22 * 512 * 262144
    let bad := den / 32 + 2 * low * 512 * 262144 + 11 * (den / 512) +
      den / 512 + 12 * (512 + 262143) * 32^22
    1000 * 15 * den > 854 * 16 * den + 1000 * 15 * bad ∧
    (29 * 524288 + 6) * 1000 < 34 * 854 * 524288 := by
  decide

/-- Transfer the scaled inventory and price bounds to any held policy. -/
theorem held_price {n y f cost : Nat} (den : 0 < n)
    (floor : 3*n ≤ 4*y)
    (inventory : 2046 * (100000*y) ≤ 100000*f + 2046 * (69125*n))
    (attempts : 2*y + f ≤ cost) :
    162*y < cost := by omega

/-- The two held policies in a throughput and price comparison may differ. -/
theorem joint {n q h cq y ch : Nat}
    (fast : 854*n < 1000*q) (slow : 1000*h < 827*n)
    (cheap : cq < 34*q) (expensive : 162*y < ch)
    (floor : 3*n ≤ 4*y) : h < q ∧ cq*y < ch*q := by
  constructor
  · omega
  · have first := Nat.mul_lt_mul_of_pos_right cheap (show 0 < y by omega)
    have last := Nat.mul_lt_mul_of_pos_right expensive (show 0 < q by omega)
    rw [Nat.mul_assoc] at first last
    rw [Nat.mul_comm y q] at last
    omega

end Routing.AgeJoint
