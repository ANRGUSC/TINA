import Std

/-!
# A simultaneous rate and price improvement

On a common integer scale n, z is the survival probability, a is age
times survival, H is the held capacity, R its price premium and q the
queue premium at H. The grid for a new rate Y has denominator 16n.
The total attempt rate T has denominator 112n.
-/

namespace Routing.SpareJoint

variable {n z a H R q Y T : Int}

def gap (n z a : Int) : Int := 7*(8*n+3*z)*(3*(n-z)+a)-12*z*(n+z)

/-- Signed numerator after both denominators have been cleared. -/
theorem signed (held : 2*(n+z)*R = n*(3*(n-z)+a))
    (queue : 7*(8*n+3*z)*q = 6*z*n) :
    n*gap n z a = 14*(n+z)*(8*n+3*z)*(R-q) := by
  have h := congrArg (fun x => 7*(8*n+3*z)*x) held
  have k := congrArg (fun x => 2*(n+z)*x) queue
  unfold gap
  rw [Int.mul_sub, Int.mul_sub _ R q]
  have eq : 14*(n+z)*(8*n+3*z)*R = n*(7*(8*n+3*z)*(3*(n-z)+a)) := by
    rw [show (14 : Int) = 7*2 by decide]
    simpa only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] using h
  have eq' : 14*(n+z)*(8*n+3*z)*q = n*(12*z*(n+z)) := by
    rw [show (14 : Int) = 7*2 by decide, show (12 : Int) = 2*6 by decide]
    simpa only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] using k
  rw [eq, eq']

theorem sign (positive : 0 < n) (live : 0 ≤ z)
    (held : 2*(n+z)*R = n*(3*(n-z)+a))
    (queue : 7*(8*n+3*z)*q = 6*z*n) :
    0 < gap n z a ↔ q < R := by
  have h := signed held queue
  have p : 0 < 14*(n+z)*(8*n+3*z) :=
    Int.mul_pos (Int.mul_pos (by decide) (by omega)) (by omega)
  constructor
  · intro g
    have u := Int.mul_pos positive g
    rw [h] at u
    by_cases e : q < R
    · exact e
    have v := Int.mul_le_mul_of_nonneg_left (show R-q ≤ 0 by omega) (Int.le_of_lt p)
    rw [Int.mul_zero] at v
    omega
  · intro g
    have u := Int.mul_pos p (show 0 < R-q by omega)
    rw [← h] at u
    by_cases e : 0 < gap n z a
    · exact e
    have v := Int.mul_le_mul_of_nonneg_left (show gap n z a ≤ 0 by omega)
      (Int.le_of_lt positive)
    rw [Int.mul_zero] at v
    omega

theorem expansion (n z a : Int) :
    gap n z a = 168*((n-z)*(n-z)) + 219*((n-z)*z) +
      56*(a*(n-z)) + 77*(a*z) - 24*(z*z) := by
  simp only [gap, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_assoc,
    Int.mul_left_comm n 3, Int.mul_left_comm z 3, Int.mul_left_comm z n,
    Int.mul_comm z n, Int.mul_comm a n, Int.mul_comm a z]
  omega

/-- Divide through by survival squared. With z held fixed as the
denominator, n/z is exp(age) and a/z is age. -/
theorem increasing {m b : Int} (live : 0 < z) (base : z ≤ n)
    (age : 0 ≤ a) (later : n < m) (old : a ≤ b) :
    gap n z a < gap m z b := by
  rw [expansion, expansion]
  have h := Int.mul_le_mul (show n-z ≤ m-z by omega)
    (show n-z ≤ m-z by omega) (by omega) (by omega)
  have i := Int.mul_lt_mul_of_pos_right (show n-z < m-z by omega) live
  have j := Int.mul_le_mul old (show n-z ≤ m-z by omega) (by omega) (by omega)
  have k := Int.mul_le_mul_of_nonneg_right old (Int.le_of_lt live)
  omega

theorem late (live : 0 < z) (age : 0 ≤ a) (lower : z ≤ 8*(n-z)) :
    0 < gap n z a := by
  rw [expansion]
  have h := Int.mul_le_mul_of_nonneg_right lower (Int.le_of_lt live)
  rw [Int.mul_assoc] at h
  have i := Int.mul_pos live live
  have j := Int.mul_nonneg (show 0 ≤ n-z by omega) (show 0 ≤ n-z by omega)
  have k := Int.mul_nonneg age (show 0 ≤ n-z by omega)
  have l := Int.mul_nonneg age (Int.le_of_lt live)
  omega

theorem chord (capacity : 8*H = 8*n+3*z) (queue : 7*(8*n+3*z)*q = 6*z*n) :
    7*H*q = 2*n*(H-n) := by
  rw [← capacity] at queue
  have h := congrArg (fun t => t*n) capacity
  simp only [Int.add_mul, Int.mul_assoc, Int.mul_sub, Int.mul_comm n H] at h queue ⊢
  omega

def step (n H R q : Int) : Int := min (11*n-8*H) (16*(R-q))

/-- The chosen increase is positive, leaves at least half of the
capacity slack, and costs at most the available premium difference. -/
theorem choice (capacity : 8*H = 8*n+3*z) (loss : z < n)
    (floor : 2*n ≤ 3*z) (better : q < R) :
    20*n ≤ 16*H ∧ 0 < step n H R q ∧
    8*(16*H+step n H R q) < 176*n ∧ step n H R q ≤ 16*(R-q) := by
  unfold step
  omega

/-- In price units the chosen queue point saves at least 5/7 of
the available premium margin. -/
theorem saving (positive : 0 < n) (base : n ≤ H) (premium : 0 ≤ q)
    (price : 7*H*q = 2*n*(H-n)) (larger : 16*H < Y)
    (small : Y-16*H ≤ 16*(R-q)) :
    n*(23*Y-32*n) + 5*(R-q)*Y ≤ 7*(3*n+R)*Y := by
  have h := Int.mul_le_mul_of_nonneg_left small (Int.le_of_lt positive)
  have j := Int.mul_le_mul_of_nonneg_right (show 16*n ≤ Y by omega)
    (show 0 ≤ R-q by omega)
  have k := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt larger) premium
  simp only [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_assoc,
    Int.mul_left_comm n 16, Int.mul_left_comm n 23, Int.mul_left_comm n 32,
    Int.mul_left_comm n H, Int.mul_comm n R, Int.mul_comm n q, Int.mul_comm n Y,
    Int.mul_comm Y q, Int.mul_comm Y R] at h j k price ⊢
  omega

/-- A faster queue point cannot beat the held price witness unless its
premium already beats the witness at held capacity. -/
theorem necessary (positive : 0 < n) (base : n ≤ H)
    (price : 7*H*q = 2*n*(H-n)) (faster : 16*H < Y)
    (bound : 23*Y-32*n ≤ T) (cheaper : n*T < 7*(3*n+R)*Y) : q < R := by
  have cap : 7*q ≤ 2*n := by
    apply Int.le_of_mul_le_mul_left _ (show 0 < H by omega)
    have sq := Int.mul_pos positive positive
    simp only [Int.mul_sub, Int.mul_assoc, Int.mul_left_comm H 7,
      Int.mul_left_comm H 2, Int.mul_comm H n] at price ⊢
    omega
  by_cases h : q < R
  · exact h
  have u := Int.mul_le_mul_of_nonneg_right cap (show 0 ≤ Y-16*H by omega)
  have v := Int.mul_le_mul_of_nonneg_right (show R ≤ q by omega) (show 0 ≤ Y by omega)
  have w := Int.mul_le_mul_of_nonneg_left bound (Int.le_of_lt positive)
  simp only [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_assoc,
    Int.mul_left_comm n 16, Int.mul_left_comm q 16, Int.mul_left_comm n 23,
    Int.mul_left_comm n 32, Int.mul_comm q H] at u price cheaper w
  omega

/-- The first two inequalities set the floor and capacity. The last two
require strict improvements over both held benchmarks. -/
def Joint (n H R Y T : Int) : Prop :=
  20*n ≤ Y ∧ 8*Y ≤ 176*n ∧ 23*Y-32*n ≤ T ∧ 16*H < Y ∧ n*T < 7*(3*n+R)*Y

theorem threshold (positive : 0 < n) (live : 0 ≤ z) (loss : z ≤ n)
    (initial : z = n → a = 0) (floor : 2*n ≤ 3*z) (premium : 0 ≤ q)
    (capacity : 8*H = 8*n+3*z) (held : 2*(n+z)*R = n*(3*(n-z)+a))
    (queue : 7*(8*n+3*z)*q = 6*z*n) :
    (∃ y t, Joint n H R y t) ↔ 0 < gap n z a := by
  have price := chord capacity queue
  have base : n ≤ H := by omega
  rw [sign positive live held queue]
  constructor
  · rintro ⟨y,t,_,_,bound,faster,cheaper⟩
    exact necessary positive base price faster bound cheaper
  · intro better
    have lt : z < n := by
      by_cases h : z = n
      · have zero := initial h
        have g := (sign positive live held queue).2 better
        rw [zero, h, expansion, Int.sub_self] at g
        simp only [Int.zero_mul, Int.mul_zero] at g
        have := Int.mul_pos positive positive
        omega
      · omega
    obtain ⟨low,more,high,small⟩ := choice capacity lt floor better
    let y := 16*H + step n H R q
    have faster : 16*H < y := by unfold y; omega
    have cut := saving (R := R) positive base premium price faster (by unfold y; omega)
    have strict := Int.mul_pos (show 0 < 5*(R-q) by omega) (show 0 < y by omega)
    exact ⟨y, 23*y-32*n, by omega, Int.le_of_lt high, Int.le_refl _, faster, by omega⟩

end Routing.SpareJoint
