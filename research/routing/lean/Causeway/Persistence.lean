import Std

/-!
# Integer certificates for the three persistence polynomials

An evaluation at numerator x and denominator n clears n^degree.
The polynomial coefficients are inputs to this argument. Identification
of the optimizing policies on the respective intervals is separate.
-/

namespace ControllerExamples.Persistence

abbrev Eval := Nat → Nat → Int

def drops (x n : Nat) : Int :=
  371631 * (↑(n^4) : Int) - 212990 * (↑(x*n^3) : Int) -
  167144 * (↑(x^2*n^2) : Int) - 25842 * (↑(x^3*n) : Int) + 1577 * (↑(x^4) : Int)

def ratioFloor (x n : Nat) : Int :=
  4782 * (↑(n^3) : Int) - 4267 * (↑(x*n^2) : Int) -
  3816 * (↑(x^2*n) : Int) - 667 * (↑(x^3) : Int)

def ratioRule (x n : Nat) : Int :=
  4112499 * (↑(n^4) : Int) - 5962587 * (↑(x*n^3) : Int) -
  6721773 * (↑(x^2*n^2) : Int) - 1473985 * (↑(x^3*n) : Int) - 70250 * (↑(x^4) : Int)

/-- Rescaling a fraction only changes its cleared denominator. At a
common denominator the numerators of the values strictly decrease. -/
structure Decreasing (F : Eval) (degree : Nat) : Prop where
  scale : ∀ x n t, F (x*t) (n*t) = (↑(t^degree) : Int) * F x n
  common : ∀ {x y n}, x < y → y ≤ n → F y n < F x n

private theorem product_step {x y u v : Nat} (le : x ≤ y) (small : u ≤ v) :
    y*u + x*v ≤ x*u + y*v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_mul, Nat.add_mul]
  have := Nat.mul_le_mul_left k small
  omega

/-- Bound the change in the single positive nonconstant monomial. -/
theorem fourth_power {x y n : Nat} (le : x ≤ y) (bound : y ≤ n) :
    y^4 + 4*(x*n^3) ≤ x^4 + 4*(y*n^3) := by
  have bx := Nat.le_trans le bound
  have h₀ := product_step le (Nat.pow_le_pow_left bx 3)
  have h₁ := product_step le (Nat.mul_le_mul (Nat.pow_le_pow_left bx 2) bound)
  have h₂ := product_step le (Nat.mul_le_mul (Nat.pow_le_pow_left bound 2) bx)
  have h₃ := product_step le (Nat.pow_le_pow_left bound 3)
  have four (a : Nat) : 4 * a = a + a + a + a := by omega
  rw [four, four]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm] at h₀ h₁ h₂ h₃ ⊢
  omega

theorem drops_decreasing : Decreasing drops 4 := by
  constructor
  · intro x n t
    simp only [drops, Nat.mul_pow, Int.ofNat_mul, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
      Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  · intro x y n lt bound
    have le := Nat.le_of_lt lt
    have pos : 0 < n := by omega
    have linear := Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (n := 3) pos)
    have square := Nat.mul_le_mul_right (n^2) (Nat.pow_le_pow_left le 2)
    have cube := Nat.mul_le_mul_right n (Nat.pow_le_pow_left le 3)
    have quartic := fourth_power le bound
    unfold drops
    omega

theorem ratio_floor_decreasing : Decreasing ratioFloor 3 := by
  constructor
  · intro x n t
    simp only [ratioFloor, Nat.mul_pow, Int.ofNat_mul, Int.mul_sub, Int.sub_mul,
      Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  · intro x y n lt bound
    have le := Nat.le_of_lt lt
    have pos : 0 < n := by omega
    have linear := Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (n := 2) pos)
    have square := Nat.mul_le_mul_right n (Nat.pow_le_pow_left le 2)
    have cube := Nat.pow_le_pow_left le 3
    unfold ratioFloor
    omega

theorem ratio_rule_decreasing : Decreasing ratioRule 4 := by
  constructor
  · intro x n t
    simp only [ratioRule, Nat.mul_pow, Int.ofNat_mul, Int.mul_sub, Int.sub_mul,
      Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  · intro x y n lt bound
    have le := Nat.le_of_lt lt
    have pos : 0 < n := by omega
    have linear := Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (n := 3) pos)
    have square := Nat.mul_le_mul_right (n^2) (Nat.pow_le_pow_left le 2)
    have cube := Nat.mul_le_mul_right n (Nat.pow_le_pow_left le 3)
    have quartic := Nat.pow_le_pow_left le 4
    unfold ratioRule
    omega

variable {F : Eval} {r x n y m a d : Nat}

/-- Compare at arbitrary denominators. The two sides are p = x/n and
q = y/m, with the common positive denominator (nm)^r cleared. -/
theorem fraction_iff (dec : Decreasing F r) (hx : x ≤ n) (hy : y ≤ m) :
    (↑(n^r) : Int) * F y m < (↑(m^r) : Int) * F x n ↔ x*m < y*n := by
  rw [← dec.scale, ← dec.scale, Nat.mul_comm m n]
  constructor
  · intro lt
    rcases Nat.lt_trichotomy (x*m) (y*n) with less | eq | greater
    · exact less
    · rw [eq] at lt
      exact False.elim (Int.lt_irrefl _ lt)
    · have := dec.common greater (Nat.mul_le_mul_right m hx)
      omega
  · intro less
    exact dec.common less (by rw [Nat.mul_comm n]; exact Nat.mul_le_mul_right n hy)

/-- A nonpositive value forces strict negativity everywhere to its right. -/
theorem negative_after (dec : Decreasing F r) (hx : x ≤ n) (hy : y ≤ m)
    (less : x*m < y*n) (nonpos : F x n ≤ 0) : F y m < 0 := by
  have ord := (fraction_iff dec hx hy).mpr less
  have upper := Int.mul_nonpos_of_nonneg_of_nonpos (Int.ofNat_nonneg (m^r)) nonpos
  apply Int.lt_of_mul_lt_mul_left _ (Int.ofNat_nonneg (n^r))
  rw [Int.mul_zero]
  exact Int.lt_of_lt_of_le ord upper

/-- Any two rational zeros in the unit interval are equal as fractions. -/
theorem single_zero (dec : Decreasing F r) (hx : x ≤ n) (hy : y ≤ m)
    (first : F x n = 0) (second : F y m = 0) : x*m = y*n := by
  rcases Nat.lt_trichotomy (x*m) (y*n) with less | eq | greater
  · have := negative_after dec hx hy less (by omega)
    omega
  · exact eq
  · have := negative_after dec hy hx greater (by omega)
    omega

/-- Adjacent points a/d and (a+1)/d strictly straddle zero. -/
def Bracket (F : Eval) (a d : Nat) : Prop :=
  a + 1 ≤ d ∧ 0 < F a d ∧ F (a+1) d < 0

/-- A bracket certifies both entire rational regions outside its interior. -/
theorem bracket_signs (dec : Decreasing F r) (br : Bracket F a d)
    (hx : x ≤ n) (pos : 0 < n) :
    (x*d ≤ a*n → 0 < F x n) ∧ ((a+1)*n ≤ x*d → F x n < 0) := by
  obtain ⟨inside, left, right⟩ := br
  have positivity : 0 < (↑(n^r) : Int) := Int.ofNat_pos.mpr (Nat.pow_pos pos)
  constructor
  · intro low
    have upper := fraction_iff dec (show a ≤ d by omega) hx
    have lower := Int.mul_pos positivity left
    apply Int.lt_of_not_ge
    intro neg
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.ofNat_nonneg (d^r)) neg
    omega
  · intro high
    have lower := fraction_iff dec hx inside
    have upper := Int.mul_neg_of_pos_of_neg positivity right
    apply Int.lt_of_not_ge
    intro nonneg
    have := Int.mul_nonneg (Int.ofNat_nonneg (d^r)) nonneg
    omega

theorem bracket_zero (dec : Decreasing F r) (br : Bracket F a d)
    (hx : x ≤ n) (pos : 0 < n) (zero : F x n = 0) :
    a*n < x*d ∧ x*d < (a+1)*n := by
  obtain ⟨left, right⟩ := bracket_signs dec br hx pos
  omega

/-- The exact dyadic intervals after forty bisections in the external
calculation, using a common denominator for each endpoint pair. -/
theorem drops_bracket : Bracket drops 2080083272838 2199023255552 := by
  unfold Bracket
  decide

theorem ratio_floor_bracket : Bracket ratioFloor 5901507150968 8796093022208 := by
  unfold Bracket
  decide

theorem ratio_rule_bracket : Bracket ratioRule 7822255229096 17592186044416 := by
  unfold Bracket
  decide

/-- Direct sign checks at seven decimal places. -/
theorem decimal_brackets :
    Bracket drops 9459123 10000000 ∧ Bracket ratioFloor 6709236 10000000 ∧
    Bracket ratioRule 4446437 10000000 := by
  unfold Bracket
  decide

end ControllerExamples.Persistence
