import Std

/-!
# Discounted stages versus a fixed horizon

With positive integer k and nonnegative integer e, one stage has mean
length e/k. On a finite rectangle clear all rational denominators. Let
A n j denote k times the distance between n fixed backups and j stages,
and d the one-step residual, both on that common scale. Only the axis
bounds, the one-step comparison and nonnegativity of A are used.
-/

namespace Routing.RareClock

def sq (x : Int) : Int := x*x

private theorem square_nonneg (x : Int) : 0 ≤ sq x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have z : 0 ≤ -x := by omega
    simpa only [sq, Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg z z

private theorem square_mono {x y : Int} (hx : 0 ≤ x) (h : x ≤ y) :
    sq x ≤ sq y := Int.mul_le_mul h h hx (Int.le_trans hx h)

private theorem square_product (x y : Int) : sq (x*y) = x*x*sq y := by
  simp only [sq, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/-- The exact Jensen deficit for the two incoming distances. -/
theorem deficit (k e x y : Int) :
    (k+e)*(k*sq x + e*sq y) - sq (k*x + e*y) = k*e*sq (x-y) := by
  simp only [sq, Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem jensen {k e x y z : Int} (hk : 0 < k) (he : 0 ≤ e)
    (hx : 0 ≤ x) (step : (k+e)*x ≤ k*y + e*z) :
    (k+e)*sq x ≤ k*sq y + e*sq z := by
  have hp : 0 < k+e := by omega
  have q := square_mono (Int.mul_nonneg (by omega) hx) step
  rw [square_product, Int.mul_assoc] at q
  have g := deficit k e y z
  have h := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hk) he) (square_nonneg (y-z))
  apply Int.le_of_mul_le_mul_left _ hp
  omega

/-- k squared times the second moment about n of a sum of j independent
geometric failure counts of mean e/k. -/
def moment (k e : Int) (n j : Nat) : Int :=
  sq (n*k - j*e) + j*e*(k+e)

theorem harmonic (k e : Int) (n j : Nat) :
    (k+e)*moment k e (n+1) (j+1) =
      k*moment k e (n+1) j + e*moment k e n (j+1) := by
  simp only [moment, sq, Int.natCast_succ, Int.mul_add, Int.add_mul,
    Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem axes {k e : Int} (hk : 0 < k) (he : 0 ≤ e) (n j : Nat) :
    moment k e n 0 = sq (n*k) ∧ sq (j*e) ≤ moment k e 0 j := by
  have h := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ (j : Int) by omega) he)
    (show 0 ≤ k+e by omega)
  simp only [moment, sq, Int.natCast_zero, Int.zero_mul, Int.sub_zero,
    Int.zero_sub, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.add_zero]
  exact ⟨trivial, by omega⟩

private theorem advance {k e d x y z : Int} {n j : Nat}
    (hk : 0 < k) (he : 0 ≤ e) (hx : 0 ≤ x)
    (step : (k+e)*x ≤ k*y + e*z)
    (left : sq y ≤ sq d * moment k e (n+1) j)
    (below : sq z ≤ sq d * moment k e n (j+1)) :
    sq x ≤ sq d * moment k e (n+1) (j+1) := by
  have h := Int.le_trans (jensen hk he hx step)
    (Int.add_le_add (Int.mul_le_mul_of_nonneg_left left (Int.le_of_lt hk))
      (Int.mul_le_mul_of_nonneg_left below he))
  apply Int.le_of_mul_le_mul_left _ (show 0 < k+e by omega)
  rw [Int.mul_left_comm (k+e) (sq d), harmonic, Int.mul_add,
    Int.mul_left_comm (sq d) k, Int.mul_left_comm (sq d) e]
  exact h

/-- The hypotheses need hold only up to the rectangle's two endpoints. -/
theorem grid (A : Nat → Nat → Int) (d k e : Int) (N J : Nat)
    (hk : 0 < k) (he : 0 ≤ e)
    (nonneg : ∀ n j, n ≤ N → j ≤ J → 0 ≤ A n j)
    (row : ∀ n, n ≤ N → A n 0 ≤ d*(n*k))
    (col : ∀ j, j ≤ J → A 0 j ≤ d*(j*e))
    (step : ∀ n j, n < N → j < J →
      (k+e)*A (n+1) (j+1) ≤ k*A (n+1) j + e*A n (j+1)) :
    sq (A N J) ≤ sq d * moment k e N J := by
  suffices all : ∀ n, n ≤ N → ∀ j, j ≤ J →
      sq (A n j) ≤ sq d * moment k e n j from all N (by omega) J (by omega)
  intro n
  induction n with
  | zero =>
    intro hn j hj
    have q := square_mono (nonneg 0 j hn hj) (col j hj)
    rw [square_product] at q
    exact Int.le_trans q (Int.mul_le_mul_of_nonneg_left
      (axes hk he 0 j).2 (square_nonneg d))
  | succ n ih =>
    intro hn j
    induction j with
    | zero =>
      intro hj
      have q := square_mono (nonneg (n+1) 0 hn hj) (row (n+1) hn)
      rw [square_product] at q
      rw [(axes hk he (n+1) 0).1]
      exact q
    | succ j inner =>
      intro hj
      exact advance hk he (nonneg _ _ hn hj) (step n j hn hj)
        (inner (by omega)) (ih (by omega) _ hj)

/-- At mean total length E, the unscaled squared distance is at most
d squared times E times (1 + E/K). Here A includes the factor K. -/
theorem matched (A : Nat → Nat → Int) (d : Int) (E K : Nat) (hk : 0 < K)
    (nonneg : ∀ n j, n ≤ E → j ≤ K → 0 ≤ A n j)
    (row : ∀ n, n ≤ E → A n 0 ≤ d*((n : Int)*K))
    (col : ∀ j, j ≤ K → A 0 j ≤ d*((j : Int)*E))
    (step : ∀ n j, n < E → j < K →
      ((K : Int)+E)*A (n+1) (j+1) ≤ K*A (n+1) j + E*A n (j+1)) :
    sq (A E K) ≤ sq d * ((K : Int)*E*(K+E)) := by
  have bound := grid A d K E E K (by omega) (by omega) nonneg row col step
  have eq : moment K E E K = (K : Int)*E*(K+E) := by
    rw [moment, Int.mul_comm (E : Int) K, Int.sub_self, sq, Int.zero_mul, Int.zero_add]
  rwa [eq] at bound

end Routing.RareClock
