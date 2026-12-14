import Std

/-!
# Strict separation of two adjacent decimal arguments

For c = v/P, the quantities x/d, y/d, z/d stand for the exponentials
with rates 27, 17, 22 divided by 32. Use a positive denominator d.
The analytic Taylor enclosure is an explicit hypothesis.
The two endpoint evaluations themselves have no hypotheses.
-/

namespace Routing.RareBracket

def P : Int := 10^20
def left : Int := 11517031396631258842
def right : Int := left + 1
def eighth : Int := 12500000000000000000

/-- Multiply 32(R-Q) by M to clear the coefficient denominators. -/
def M : Int := 166172688
def lin : Int := 7733406879
def w27 : Int := 338499920
def w17 : Int := 198372240
def w22 : Int := 1060583760
def cross : Int := 12874950

theorem coefficients :
    0 < M ∧ 0 < P ∧ 0 < left ∧ 4*right < P ∧
    (2992*121)*lin = (184469*121 - 1829*2992)*M ∧
    27*w27 = 55*M ∧ 289*w17 = 345*M ∧
    1331*w22 = (570*11 + 2225)*M ∧ 968*cross = 75*M := by decide

/-- Simultaneous denominator for the terms of the Taylor series at
-k v/(32P), through degree n. -/
def den : Nat → Int
  | 0 => 1
  | n+1 => (n+1 : Nat) * (32*P) * den n

/-- Multiply the preceding sum by the next denominator ratio and
append the new signed power. -/
def poly (k v : Int) : Nat → Int
  | 0 => 1
  | n+1 => (n+1 : Nat) * (32*P) * poly k v n + (-(k*v))^(n+1)

def T := den 14
def lo (k v : Int) := 14 * (32*P) * poly k v 13
def hi (k v : Int) := poly k v 14

theorem common_scale (k v : Int) :
    T = 14 * (32*P) * den 13 ∧ hi k v = lo k v + (-(k*v))^14 := by
  exact ⟨rfl, rfl⟩

/-- A value u/d lies between the odd and even partial sums. -/
def Enclosed (k v d u : Int) : Prop := lo k v*d ≤ u*T ∧ u*T ≤ hi k v*d

def Fits (v d x y z : Int) : Prop :=
  0 < d ∧ Enclosed 27 v d x ∧ Enclosed 17 v d y ∧ Enclosed 22 v d z

/-- Numerator on denominator M P d. The coefficient of x is negative.
Those of y and z are positive on the interval of interest. -/
def gap (v d x y z : Int) :=
  ((-5*M + w27 - w17 - w22)*P + lin*v)*d -
    (w27*P)*x + (w17*P)*y + (w22*P + cross*v)*z

theorem expand (v d x y z : Int) :
    gap v d x y z =
      -5*M*P*d + lin*v*d + w27*P*(d-x) - w17*P*(d-y) -
      w22*P*(d-z) + cross*v*z := by
  simp only [gap, Int.mul_sub, Int.sub_mul, Int.add_mul]
  omega

def lower (v : Int) := gap v T (hi 27 v) (lo 17 v) (lo 22 v)
def upper (v : Int) := gap v T (lo 27 v) (hi 17 v) (hi 22 v)

theorem scale_pos : 0 < T := by decide +kernel

theorem feasible :
    Fits left T (lo 27 left) (hi 17 left) (hi 22 left) ∧
    Fits right T (hi 27 right) (lo 17 right) (lo 22 right) := by
  unfold Fits Enclosed
  decide +kernel

/-- Both interval endpoint tests are exact computations in the kernel. -/
theorem endpoints :
    -14*M*T < lower left ∧ upper left < -13*M*T ∧
     29*M*T < lower right ∧ upper right < 30*M*T := by decide +kernel

theorem rescale (v d x y z a : Int) :
    gap v d x y z * a = gap v (d*a) (x*a) (y*a) (z*a) := by
  simp only [gap, Int.add_mul, Int.sub_mul, Int.mul_assoc]

theorem monotone {v d x y z x' y' z' : Int} (hv : 0 ≤ v)
    (hx : x' ≤ x) (hy : y ≤ y') (hz : z ≤ z') :
    gap v d x y z ≤ gap v d x' y' z' := by
  have a := Int.mul_le_mul_of_nonneg_left hx (by decide : 0 ≤ w27*P)
  have b := Int.mul_le_mul_of_nonneg_left hy (by decide : 0 ≤ w17*P)
  have c := Int.mul_le_mul_of_nonneg_left hz (Int.add_nonneg
    (by decide : 0 ≤ w22*P) (Int.mul_nonneg (by decide : 0 ≤ cross) hv))
  unfold gap
  omega

/-- Transfer both interval bounds to inputs with any common denominator. -/
theorem squeeze {v d x y z : Int} (hv : 0 ≤ v) (h : Fits v d x y z) :
    lower v*d ≤ gap v d x y z*T ∧ gap v d x y z*T ≤ upper v*d := by
  obtain ⟨_, ⟨x₀,x₁⟩, ⟨y₀,y₁⟩, ⟨z₀,z₁⟩⟩ := h
  simp only [lower, upper, rescale, Int.mul_comm T d]
  exact ⟨monotone hv x₁ y₀ z₀, monotone hv x₀ y₁ z₁⟩

theorem separation {v d x y z a b : Int}
    (hv : 0 ≤ v) (h : Fits v d x y z)
    (ha : a*M*T < lower v) (hb : upper v < b*M*T) :
    a*M*d < gap v d x y z ∧ gap v d x y z < b*M*d := by
  obtain ⟨l,u⟩ := squeeze hv h
  have low := Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_right ha h.1) l
  have high := Int.lt_of_le_of_lt u (Int.mul_lt_mul_of_pos_right hb h.1)
  rw [Int.mul_assoc (a*M), Int.mul_comm T d, ← Int.mul_assoc] at low
  rw [Int.mul_assoc (b*M), Int.mul_comm T d, ← Int.mul_assoc] at high
  exact ⟨Int.lt_of_mul_lt_mul_right low (Int.le_of_lt scale_pos),
         Int.lt_of_mul_lt_mul_right high (Int.le_of_lt scale_pos)⟩

theorem margins {d x y z d' x' y' z' : Int}
    (h : Fits left d x y z) (h' : Fits right d' x' y' z') :
    (-14*M*d < gap left d x y z ∧ gap left d x y z < -13*M*d) ∧
    (29*M*d' < gap right d' x' y' z' ∧ gap right d' x' y' z' < 30*M*d') :=
  ⟨separation (by decide) h endpoints.1 endpoints.2.1,
   separation (by decide) h' endpoints.2.2.1 endpoints.2.2.2⟩

theorem strict_signs {d x y z d' x' y' z' : Int}
    (h : Fits left d x y z) (h' : Fits right d' x' y' z') :
    gap left d x y z < 0 ∧ 0 < gap right d' x' y' z' := by
  obtain ⟨⟨_,lo'⟩,hi',_⟩ := margins h h'
  exact ⟨Int.lt_trans lo' (Int.mul_neg_of_neg_of_pos (by decide) h.1),
    Int.lt_trans (Int.mul_pos (by decide) h'.1) hi'⟩

/-- At c = 1/8 the limiting gap is between 0.42 and 0.43. -/
theorem eighth_bounds :
    8*eighth = P ∧ 42000000000000000000*M*T < lower eighth ∧
    upper eighth < 43000000000000000000*M*T := by decide +kernel

theorem eighth_test {d x y z : Int} (h : Fits eighth d x y z) :
    42*(M*P*d) < 100*gap eighth d x y z ∧
    100*gap eighth d x y z < 43*(M*P*d) := by
  obtain ⟨a,b⟩ := separation (by decide) h eighth_bounds.2.1 eighth_bounds.2.2
  rw [show 42*(M*P*d) = 100*(42000000000000000000*M*d) by
    rw [← Int.mul_assoc, ← Int.mul_assoc 100, show 42*(M*P) = 100*(42000000000000000000*M) by decide],
    show 43*(M*P*d) = 100*(43000000000000000000*M*d) by
      rw [← Int.mul_assoc, ← Int.mul_assoc 100, show 43*(M*P) = 100*(43000000000000000000*M) by decide]]
  exact ⟨Int.mul_lt_mul_of_pos_left a (by decide), Int.mul_lt_mul_of_pos_left b (by decide)⟩

/-! ## The derivative and the finite-horizon error -/

/-- Numerator on denominator 32 M d. Here t/d stands for
(1 - 22 c/32) exp(-22 c/32). -/
def slope (d x y z t : Int) :=
  32*lin*d + 27*w27*x - 17*w17*y - 22*w22*z + 32*cross*t

theorem slope_floor {d x y z t : Int} (hd : 0 < d)
    (hx : 101*d ≤ 128*x) (hy : y ≤ d) (hz : z ≤ d) (ht : 0 ≤ t) :
    42*(32*M*d) < slope d x y z t ∧
    21248283*(32*M*d) ≤ 495616*slope d x y z t := by
  unfold slope M lin w27 w17 w22 cross
  omega

/-- Scale the allowance ((48 + 139/8)c + (448 + 672/E)c²)/E by
8 E² d, with c = x/d and c² = y/d. -/
def allowance (E x y : Int) : Int :=
  523*E*x + 8*(448*E + 672)*y

theorem error_constant {E d x y : Int} (hE : 40 ≤ E) (hd : 0 < d)
    (hx : 8*x ≤ d) (hy : 64*y ≤ d) :
    40*allowance E x y ≤ 4939*(E*d) ∧ allowance E x y < 126*(E*d) := by
  have sx := Int.mul_le_mul_of_nonneg_left hx (by omega : 0 ≤ E)
  have sy := Int.mul_le_mul_of_nonneg_left hy (by omega : 0 ≤ E)
  have se := Int.mul_le_mul_of_nonneg_right hE (Int.le_of_lt hd)
  simp only [allowance, Int.mul_assoc, Int.add_mul, Int.mul_left_comm E 8,
    Int.mul_left_comm E 64] at *
  omega

/-- Put the distance to the limiting root and the absolute limiting
gap at the finite root on the same denominator d. The last two
hypotheses are supplied by the slope estimate and the error bound. -/
theorem crossing {E d x y distance value : Int} (hE : 40 ≤ E) (hd : 0 < d)
    (hx : 8*x ≤ d) (hy : 64*y ≤ d)
    (rise : 42*distance ≤ value)
    (err : 8*E*E*value ≤ allowance E x y) :
    8*E*distance < 3*d := by
  have a := (error_constant hE hd hx hy).2
  have nn : 0 ≤ 8*E*E := Int.mul_nonneg (by omega) (by omega)
  have h := Int.lt_of_le_of_lt
    (Int.mul_le_mul_of_nonneg_left rise nn) (Int.lt_of_le_of_lt err a)
  apply Int.lt_of_mul_lt_mul_left _ (by omega : 0 ≤ 42*E)
  simp only [Int.mul_assoc, Int.mul_left_comm E 42, Int.mul_left_comm E 8,
    Int.mul_left_comm E 3] at h ⊢
  omega

end Routing.RareBracket
