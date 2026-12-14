import Std

/-!
# A uniform bound for recency continuation costs

Inputs are the redraw rows and copy outcomes for the seven destinations
of a complete epoch. The finite reduction to those rows is separate.
Copy and redraw have integer weights c and r. With d the common scale,
s.x represents d X, s.y represents d Y, and s.g represents d (Y-X).
All recurrences, interval bounds and residual comparisons use integers.
-/

namespace Routing.QueueBounds

structure Core where
  d : Int
  x : Int
  y : Int
  z : Int
  w : Int
  u : Int

def Core.g (s : Core) := s.y - s.x

def total (c r : Nat) : Int := c + (r : Int)

/-- The five redraw rows needed to continue the seven destination types. -/
def a00 (s : Core) := 16*s.d + s.w + 10*s.x + 5*s.z
def a10 (s : Core) := 16*s.d + 20*s.x + 5*s.y
def a20 (s : Core) := 17*s.d + 15*s.x + 15*s.y
def a21 (s : Core) := 48*s.d + 15*s.x + 15*s.y
def a31 (s : Core) := 49*s.d + 15*s.x + 15*s.y

def redrawX (s : Core) := a10 s - a00 s
def redrawG (s : Core) := a20 s - a10 s

/-- Subtract the empty-queue baseline on nonzero masks and the
full-queue baseline on the all-blocked mask. -/
def advance (c r : Nat) (s : Core) : Core :=
  { d := 32 * total c r * s.d
    x := c * (32*s.x) + r * redrawX s
    y := c * (32*s.y) + r * (a20 s - a00 s)
    z := c * (32*(s.d + s.y)) + r * (a21 s - a00 s)
    w := c * (32*(-s.d)) + r * (a21 s - a31 s)
    u := c * (32*(-s.d)) + r * (a20 s - a31 s) }

def costs (c r : Nat) : Nat → Core
  | 0 => ⟨1,0,0,0,0,0⟩
  | n+1 => advance c r (costs c r n)

theorem denominator (c r n : Nat) : (costs c r n).d = (32 * total c r)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [costs, advance, Int.pow_succ]
    dsimp only
    rw [ih, Int.mul_comm]

theorem positive {c r : Nat} (h : 0 < c+r) (n : Nat) : 0 < (costs c r n).d := by
  rw [denominator]
  unfold total
  exact Int.pow_pos (by omega)

theorem first (c r : Nat) :
    (costs c r 1).x = 0 ∧ (costs c r 1).g = r := by
  simp [costs, advance, Core.g, redrawX, a00, a10, a20]

theorem offsets (c r : Nat) (s : Core) :
    let t := advance c r s
    t.z - t.y = (31 * total c r + c) * s.d ∧
    t.w = -(total c r + 31*c) * s.d ∧ t.u = -t.d := by
  simp only [advance, a20, a21, a31, total, Int.mul_add, Int.add_mul, Int.mul_sub,
    Int.mul_neg, Int.neg_mul, Int.mul_assoc, Int.mul_left_comm (c : Int) 32,
    Int.mul_left_comm (r : Int) 48, Int.mul_left_comm (r : Int) 49,
    Int.mul_left_comm (r : Int) 17]
  omega

theorem redraw_identity (s : Core) :
    redrawX s = 10*s.x - 5*(s.z-s.y) - s.w ∧
    redrawG s = 10*s.g + s.d + 5*s.x := by
  unfold redrawX redrawG a00 a10 a20 Core.g
  omega

/-- Eliminate Z and W after the first whole epoch. -/
theorem reduced_x (c r : Nat) (s : Core) :
    let t := advance c r s
    16 * total c r * redrawX t =
      160 * total c r * t.x - (77 * total c r - 13*c) * t.d := by
  dsimp only
  obtain ⟨z,w,_⟩ := offsets c r s
  rw [(redraw_identity _).1, z, w,
    show (advance c r s).d = 32 * total c r * s.d from rfl]
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.neg_mul,
    Int.add_mul, Int.mul_assoc, Int.mul_left_comm (total c r) 10,
    Int.mul_left_comm (total c r) 5, Int.mul_left_comm (total c r) 31,
    Int.mul_left_comm (total c r) 32, Int.mul_left_comm (c : Int) 32,
    Int.mul_left_comm (total c r) (c : Int)]
  omega

theorem reduced_g (c r : Nat) (s : Core) :
    (advance c r s).g = c * (32*s.g) + r * (10*s.g + s.d + 5*s.x) := by
  rw [← (redraw_identity s).2]
  simp only [Core.g, advance, redrawG, redrawX, Int.mul_sub]
  omega

/-- The two-coordinate recurrence. The first line is multiplied by
16(c+r) to keep the redraw intercept integral. -/
theorem recurrence (c r n : Nat) :
    let s := costs c r (n+1)
    let t := costs c r (n+2)
    let D := total c r
    16 * D * t.x = c * (512 * D * s.x) +
      r * (160 * D * s.x - (77 * D - 13*c)*s.d) ∧
    t.g = c * (32*s.g) + r * (10*s.g + s.d + 5*s.x) := by
  let s := costs c r (n+1)
  let D := total c r
  have hx : 16 * D * redrawX s =
      160 * D * s.x - (77 * D - 13*c)*s.d := reduced_x c r (costs c r n)
  refine ⟨?_, reduced_g c r s⟩
  change 16 * D * (c * (32*s.x) + r * redrawX s) =
    c * (512 * D * s.x) + r * (160 * D * s.x - (77 * D - 13*c)*s.d)
  rw [← hx, Int.mul_add, Int.mul_left_comm (16*D) (r : Int),
    Int.mul_left_comm (16*D) (c : Int)]
  rw [Int.mul_assoc 16 D, Int.mul_left_comm D 32, ← Int.mul_assoc 16 32, Int.mul_assoc 512]
  rfl

/-! ## An invariant for arbitrarily many epochs -/

/-- In normalized coordinates, X lies in [-1/4,0], G in [-1/64,1/16]. -/
def Box (d x g : Int) : Prop :=
  -d ≤ 4*x ∧ x ≤ 0 ∧ -d ≤ 64*g ∧ 16*g ≤ d

theorem mix {u v d e x y g k : Int} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (p : Box d x g) (q : Box e y k) :
    Box (u*d + v*e) (u*x + v*y) (u*g + v*k) := by
  obtain ⟨a,b,c,f⟩ := p
  obtain ⟨i,j,l,m⟩ := q
  have ha := Int.mul_le_mul_of_nonneg_left a hu
  have hb := Int.mul_le_mul_of_nonneg_left b hu
  have hc := Int.mul_le_mul_of_nonneg_left c hu
  have hf := Int.mul_le_mul_of_nonneg_left f hu
  have hi := Int.mul_le_mul_of_nonneg_left i hv
  have hj := Int.mul_le_mul_of_nonneg_left j hv
  have hl := Int.mul_le_mul_of_nonneg_left l hv
  have hm := Int.mul_le_mul_of_nonneg_left m hv
  simp only [Box, Int.mul_zero, Int.mul_neg, Int.mul_left_comm u 4, Int.mul_left_comm v 4,
    Int.mul_left_comm u 64, Int.mul_left_comm v 64, Int.mul_left_comm u 16,
    Int.mul_left_comm v 16] at *
  omega

/-- The redraw terms have scale 32 d. For X their sharper range is
[-117/512,-64/512], for G it is [-13/1024,13/256]. -/
theorem redraw_bounds (c r : Nat) (s : Core) (hd : 0 ≤ s.d)
    (h : Box (advance c r s).d (advance c r s).x (advance c r s).g) :
    let t := advance c r s
    (-117)*t.d ≤ 16*redrawX t ∧ 16*redrawX t ≤ -64*t.d ∧
    -13*t.d ≤ 32*redrawG t ∧ 32*redrawG t ≤ 52*t.d := by
  let t := advance c r s
  have hc := Int.mul_nonneg (Int.ofNat_nonneg c) hd
  have hr := Int.mul_nonneg (Int.ofNat_nonneg r) hd
  have hz : t.z - t.y = 32*(c*s.d) + 31*(r*s.d) := by
    rw [show t.z - t.y = _ from (offsets c r s).1]
    simp only [total, Int.add_mul, Int.mul_add, Int.mul_assoc]
    omega
  have hw : t.w = -(32*(c*s.d) + r*s.d) := by
    rw [show t.w = _ from (offsets c r s).2.1]
    simp only [total, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_assoc]
    omega
  have ht : t.d = 32*(c*s.d) + 32*(r*s.d) := by
    simp only [t, advance, total, Int.add_mul, Int.mul_add, Int.mul_assoc]
  have hb : Box t.d t.x t.g := h
  unfold Box at hb
  obtain ⟨hx,hg⟩ := redraw_identity t
  change -117*t.d ≤ 16*redrawX t ∧ 16*redrawX t ≤ -64*t.d ∧
    -13*t.d ≤ 32*redrawG t ∧ 32*redrawG t ≤ 52*t.d
  omega

theorem advance_box (c r : Nat) (s : Core) (h : Box s.d s.x s.g)
    (draw : Box (32*s.d) (redrawX s) (redrawG s)) :
    Box (advance c r s).d (advance c r s).x (advance c r s).g := by
  have same : Box (32*s.d) (32*s.x) (32*s.g) := by unfold Box at *; omega
  have m := mix (Int.ofNat_nonneg c) (Int.ofNat_nonneg r) same draw
  rw [reduced_g, ← (redraw_identity s).2]
  have d : (advance c r s).d = c*(32*s.d) + r*(32*s.d) := by
    simp only [advance, total, Int.mul_add, Int.add_mul, Int.mul_assoc,
      Int.mul_left_comm (c : Int) 32, Int.mul_left_comm (r : Int) 32]
  rw [d]
  exact m

/-- A zero total weight gives the zero vector after the first step.
For positive total weight, denominator and positive justify normalization. -/
theorem invariant (c r n : Nat) :
    let s := costs c r n
    Box s.d s.x s.g := by
  induction n with
  | zero => simp [costs, Core.g, Box]
  | succ n ih =>
    refine advance_box c r (costs c r n) ih ?_
    cases n with
    | zero => simp [costs, Box, redrawX, redrawG, a10, a20, a00]
    | succ n =>
      have hd : 0 ≤ (costs c r n).d := by
        rw [denominator]
        unfold total
        exact Int.pow_nonneg (by omega)
      have h := redraw_bounds c r (costs c r n) hd ih
      rw [costs]
      dsimp only [Box] at h ⊢
      omega

/-! ## The exceptional residuals

The four entries of a degree-three row already include the multiplicities
of flag assignments. Its variables are copy and redraw weights in that order.
-/

def cubic (c r a b d e : Int) : Int :=
  a*(r*(r*r)) + b*(c*(r*r)) + d*(c*(c*r)) + e*(c*(c*c))

theorem cubic_nonnegative {c r a b d e : Int} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ cubic c r a b d e := by
  have sq := Int.mul_nonneg hr hr
  have u := Int.mul_nonneg ha (Int.mul_nonneg hr sq)
  have v := Int.mul_nonneg hb (Int.mul_nonneg hc sq)
  have w := Int.mul_nonneg hd (Int.mul_nonneg hc (Int.mul_nonneg hc hr))
  have z := Int.mul_nonneg he (Int.mul_nonneg hc (Int.mul_nonneg hc hc))
  unfold cubic
  omega

theorem elevate (c r q : Int) :
    cubic c r (-q) (5120-q) 10240 5120 =
      (c+r) * (5120*(c*(c+r)) - q*(r*r)) := by
  simp only [cubic, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.neg_mul,
    Int.mul_assoc, Int.mul_left_comm c 5120, Int.mul_left_comm r 5120,
    Int.mul_left_comm c q, Int.mul_left_comm r q, Int.mul_left_comm r c, Int.mul_comm r c]
  omega

/-- For prefix length ℓ, divide by 1024(c+r)² to recover the test value. -/
def residual (ℓ c r : Nat) : Int :=
  5120 * (c * total c r) - (60 - 10*(ℓ : Int)) * ((r : Int)*r)

theorem row_iff {c r : Nat} (h : 0 < c+r) (ℓ : Nat) :
    let q := 60 - 10*(ℓ : Int)
    0 ≤ cubic c r (-q) (5120-q) 10240 5120 ↔ 0 ≤ residual ℓ c r := by
  dsimp only
  rw [elevate]
  change 0 ≤ total c r * residual ℓ c r ↔ _
  have ht : 0 < total c r := by unfold total; omega
  constructor
  · intro a
    exact Int.le_of_mul_le_mul_left (by simpa only [Int.mul_zero] using a) ht
  · exact Int.mul_nonneg (by omega)

theorem worst_prefix (ℓ c r : Nat) : residual 0 c r ≤ residual ℓ c r := by
  have t := Int.mul_nonneg (Int.ofNat_nonneg ℓ)
    (Int.mul_nonneg (Int.ofNat_nonneg r) (Int.ofNat_nonneg r))
  simp only [residual, Int.sub_mul, Int.mul_assoc, Int.natCast_zero, Int.zero_mul]
  omega

/-- With p = c/(c+r), the normalized sign is that of 256p - 3(1-p)². -/
def sign (c r : Nat) := 256 * (c * total c r) - 3 * ((r : Int)*r)

theorem worst_value (c r : Nat) : residual 0 c r = 20 * sign c r := by
  simp only [residual, sign, Int.natCast_zero, Int.mul_zero]
  omega

private theorem square_identity (c d : Int) :
    67 * (16*d)^2 - (131*d - 3*c)^2 =
      3 * (256*(c*d) - 3*((d-c)*(d-c))) := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_left_comm d 16, Int.mul_left_comm d 131,
    Int.mul_left_comm d 3, Int.mul_left_comm c 3, Int.mul_left_comm c 131,
    Int.mul_comm d c]
  omega

/-- Since 131(c+r)-3c is positive for positive total weight, the square
test is exactly p ≥ (131 - 16√67)/3. -/
theorem square_iff (c r : Nat) :
    0 ≤ sign c r ↔ (131*total c r - 3*c)^2 ≤ 67 * (16*total c r)^2 := by
  have h := square_identity c (total c r)
  rw [show total c r - (c : Int) = r by unfold total; omega] at h
  unfold sign
  omega

/-- The exceptional observation requires one preceding epoch and two
remaining epochs. k counts any additional preceding epochs. -/
def residualTest (E c r : Nat) : Prop :=
  ∀ k : Nat, k+3 = E → ∀ ℓ ≤ 1, 0 ≤ residual ℓ c r

theorem residual_iff (E c r : Nat) :
    residualTest E c r ↔ E ≤ 2 ∨ 0 ≤ sign c r := by
  constructor
  · intro h
    by_cases e : E ≤ 2
    · exact Or.inl e
    have w := h (E-3) (by omega) 0 (by omega)
    rw [worst_value] at w
    omega
  · rintro (short | good) k hk ℓ _
    · omega
    · apply Int.le_trans _ (worst_prefix ℓ c r)
      rw [worst_value]
      omega

theorem threshold_iff {E : Nat} (hE : 3 ≤ E) (c r : Nat) :
    residualTest E c r ↔ (131*total c r - 3*c)^2 ≤ 67 * (16*total c r)^2 := by
  rw [← square_iff, residual_iff]
  omega

/-- Difference between the fixed-priority and recency rows at four epochs. -/
theorem four_gain (c r : Int) :
    cubic c r 2514060 5973248 4403200 950272 -
    cubic c r 2504460 5963648 4403200 950272 = 9600 * ((c+r)*(r*r)) := by
  unfold cubic
  rw [Int.add_mul]
  omega

theorem sign_iff (c r : Nat) :
    0 ≤ sign c r ↔ 3*(r*r) ≤ 256*(c*(c+r)) := by
  rw [← Int.ofNat_le]
  simp only [sign, total, Int.ofNat_mul, Int.ofNat_add]
  omega

theorem exceptional_cubics {c r : Nat} (h : 0 < c+r) (E : Nat) :
    (∀ k : Nat, k+3 = E → ∀ ℓ : Nat, ℓ ≤ 1 →
      let q := 60 - 10*(ℓ : Int)
      0 ≤ cubic c r (-q) (5120-q) 10240 5120) ↔
    E ≤ 2 ∨ 3*(r*r) ≤ 256*(c*(c+r)) := by
  rw [← sign_iff, ← residual_iff]
  constructor
  · intro rows k hk ℓ he
    exact (row_iff h ℓ).mp (rows k hk ℓ he)
  · intro valid k hk ℓ he
    exact (row_iff h ℓ).mpr (valid k hk ℓ he)

/-- A concrete bracket for the normalized crossing, between 1/88 and 1/87. -/
theorem bracket {E : Nat} (hE : 3 ≤ E) :
    ¬ residualTest E 1 87 ∧ residualTest E 1 86 := by
  rw [residual_iff, residual_iff, sign_iff, sign_iff]
  omega

/-! ## A single reachable repair

Consider k preliminary epochs where A always succeeds. For k > 0 the
subsequent failure of A requires a redraw. Relative to the three-epoch
case, the weight multiplier has denominator (2(c+r))^k.
-/

def factor (c r : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => r * (2*c+r)^k

def change (k c r : Nat) : Int := factor c r k * residual 0 c r

/-- A strictly negative residual cannot be masked by a zero prefix weight. -/
theorem repair_iff (k c r : Nat) :
    change k c r < 0 ↔ 256*(c*(c+r)) < 3*(r*r) := by
  rw [← Nat.not_le, ← sign_iff, Int.not_le]
  unfold change
  rw [worst_value]
  constructor
  · intro lt
    have h : 20 * sign c r < 0 :=
      Int.lt_of_mul_lt_mul_left (by simpa only [Int.mul_zero] using lt)
        (Int.ofNat_nonneg (factor c r k))
    omega
  · intro lt
    have hr : 0 < r := by
      by_cases hr : r = 0
      · have h := (sign_iff c r).mpr (by simp [hr])
        omega
      · omega
    have pos : 0 < factor c r k := by
      cases k with
      | zero => exact Nat.zero_lt_one
      | succ k => exact Nat.mul_pos hr (Nat.pow_pos (by omega))
    exact Int.mul_neg_of_pos_of_neg (Int.ofNat_pos.mpr pos) (by omega)

theorem witness_iff (k c r : Nat) :
    change k c r < 0 ↔ ¬residualTest (k+3) c r := by
  rw [repair_iff, residual_iff, sign_iff]
  omega

end Routing.QueueBounds
