import Sea.QueueBounds

/-!
# The centered recency loss at every horizon

Use the redraw rows of Sea.QueueBounds. With copy and redraw weights
c and r, all n-epoch continuation numerators use scale D^n, where
D = 32(c+r). A stationary mixture of the two baseline states restores
the absolute cost. Two pairs of triangular recurrences then give the
closed formula for the centered loss at horizon n+2.
-/

namespace Routing.RareLocal

open QueueBounds

def scale (c r : Nat) : Int := 32 * total c r
def root (c r : Nat) : Int := scale c r - 22*r
def offset (s : Core) : Int := s.w + 5*(s.z - s.y)

/-- Center the stationary mixture of the live and dead continuation
baselines, in units of 32 times expected loss. -/
def mean (c r : Nat) : Nat → Int
  | 0 => 0
  | n+1 =>
    let s := costs c r n
    scale c r * mean c r n + r * (31*a00 s + a31 s - 96*s.d)

def state (c r n : Nat) := costs c r (n+1)

/-- The initial sample uses the empty row. At horizon n+2 this is
D^(n+1) times (32 times expected drops minus 3(n+2)). -/
def loss (c r n : Nat) : Int :=
  let s := state c r n
  mean c r (n+1) + a00 s - 3*s.d

theorem offset_advance (c r : Nat) (s : Core) :
    offset (advance c r s) = 4*(scale c r * s.d) + 26*(r*s.d) := by
  obtain ⟨z,w,_⟩ := offsets c r s
  unfold offset
  rw [z, w]
  simp only [scale, total, Int.neg_mul, Int.add_mul, Int.mul_assoc]
  omega

theorem offset_scaled (c r n : Nat) :
    let s := state c r n
    scale c r * offset s = 4*(scale c r * s.d) + 26*(r*s.d) := by
  change scale c r * offset (advance c r (costs c r n)) =
    4*(scale c r * (scale c r * (costs c r n).d)) +
    26*(r*(scale c r * (costs c r n).d))
  rw [offset_advance, Int.mul_add, Int.mul_left_comm (scale c r) 4,
    Int.mul_left_comm (scale c r) 26, Int.mul_left_comm (scale c r) (r : Int)]

theorem offset_next (c r n : Nat) :
    offset (state c r (n+1)) = scale c r * offset (state c r n) := by
  exact (offset_advance c r (state c r n)).trans (offset_scaled c r n).symm

theorem reduced (c r : Nat) (s : Core) :
    (advance c r s).x = root c r * s.x - r*offset s ∧
    (advance c r s).g = root c r * s.g + r*(s.d + 5*s.x) := by
  constructor
  · change c * (32*s.x) + r * redrawX s = _
    rw [(redraw_identity s).1]
    simp only [offset, root, scale, total, Int.mul_add, Int.add_mul, Int.sub_mul,
      Int.mul_sub, Int.mul_assoc, Int.mul_left_comm (c : Int) 32,
      Int.mul_left_comm (r : Int) 10]
    omega
  · rw [reduced_g]
    simp only [root, scale, total, Int.mul_add, Int.add_mul, Int.sub_mul,
      Int.mul_assoc, Int.mul_left_comm (c : Int) 32, Int.mul_left_comm (r : Int) 10]
    omega

def marginal (s : Core) : Int :=
  454*s.d + 16*offset s + 190*s.x + 60*s.g

private theorem restored (c r : Nat) (s : Core) :
    r*(31*a00 s + a31 s - 96*s.d) + a00 (advance c r s) - scale c r*a00 s =
    r*marginal s + (4*(scale c r*s.d) + 26*(r*s.d) - scale c r*offset s) := by
  simp only [a00, a31, advance, redrawX, a10, a21, marginal, offset, Core.g,
    scale, total, Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_neg,
    Int.mul_assoc, Int.mul_left_comm (c : Int) 32, Int.mul_left_comm (r : Int) 5,
    Int.mul_left_comm (c : Int) 5, Int.mul_left_comm (c : Int) 10,
    Int.mul_left_comm (c : Int) 16, Int.mul_left_comm (r : Int) 20,
    Int.mul_left_comm (r : Int) 10, Int.mul_left_comm (r : Int) 15,
    Int.mul_left_comm (r : Int) 16, Int.mul_left_comm (r : Int) 31,
    Int.mul_left_comm (r : Int) 48, Int.mul_left_comm (r : Int) 49,
    Int.mul_left_comm (r : Int) 60, Int.mul_left_comm (r : Int) 96,
    Int.mul_left_comm (r : Int) 190, Int.mul_left_comm (r : Int) 454]
  omega

theorem loss_next (c r n : Nat) :
    loss c r (n+1) = scale c r * loss c r n + r*marginal (state c r n) := by
  let s := state c r n
  have eq := restored c r s
  rw [show scale c r * offset s = _ from offset_scaled c r n] at eq
  change scale c r * mean c r (n+1) +
    r*(31*a00 s + a31 s - 96*s.d) + a00 (advance c r s) - 3*(scale c r*s.d) =
    scale c r * (mean c r (n+1) + a00 s - 3*s.d) + r*marginal s
  rw [Int.mul_sub (scale c r), Int.mul_add (scale c r), Int.mul_left_comm (scale c r) 3]
  unfold s at *
  omega

/-! Two triangular pairs, with diagonal multipliers root and scale. -/

def U (s : Core) : Int := offset s + 22*s.x
def W (s : Core) : Int := 1195*offset s + 24640*s.x + 7260*s.g - 330*s.d
def Z (s : Core) : Int := 22*(55264*s.d + 816*offset s)
def H (c r n : Nat) : Int := 2662*loss c r n + W (state c r n)

theorem U_next (c r n : Nat) :
    U (state c r (n+1)) = root c r * U (state c r n) := by
  unfold U
  rw [offset_next]
  have x : (state c r (n+1)).x = _ := (reduced c r (state c r n)).1
  rw [x]
  simp only [root, Int.mul_add, Int.sub_mul, Int.mul_assoc, Int.mul_sub,
    Int.mul_left_comm (scale c r) 22, Int.mul_left_comm (r : Int) 22]
  omega

theorem W_next (c r n : Nat) :
    W (state c r (n+1)) = root c r * W (state c r n) + 1650*r*U (state c r n) := by
  let s := state c r n
  have x : (state c r (n+1)).x = _ := (reduced c r s).1
  have g : (state c r (n+1)).g = _ := (reduced c r s).2
  have d : (state c r (n+1)).d = scale c r * s.d := rfl
  unfold W U
  rw [offset_next, x, g, d]
  simp only [s, root, Int.mul_add, Int.sub_mul, Int.mul_assoc, Int.mul_sub,
    Int.mul_left_comm (scale c r) 1195, Int.mul_left_comm (scale c r) 24640,
    Int.mul_left_comm (scale c r) 7260, Int.mul_left_comm (scale c r) 330,
    Int.mul_left_comm (r : Int) 1195, Int.mul_left_comm (r : Int) 24640,
    Int.mul_left_comm (r : Int) 7260, Int.mul_left_comm (r : Int) 330,
    Int.mul_left_comm (r : Int) 5, Int.mul_left_comm (r : Int) 22]
  omega

theorem Z_next (c r n : Nat) :
    Z (state c r (n+1)) = scale c r * Z (state c r n) := by
  unfold Z
  rw [offset_next, Int.mul_left_comm (scale c r) 22, Int.mul_add (scale c r),
    Int.mul_left_comm (scale c r) 55264, Int.mul_left_comm (scale c r) 816]
  rfl

theorem H_next (c r n : Nat) :
    H c r (n+1) = scale c r * H c r n + r*Z (state c r n) := by
  unfold H
  rw [loss_next, W_next]
  have h (s : Core) : 2662*marginal s - 22*W s + 1650*U s = Z s := by
    unfold marginal W U Z
    omega
  rw [← h]
  simp only [root, Int.mul_add, Int.sub_mul, Int.mul_assoc, Int.mul_sub,
    Int.mul_left_comm (scale c r) 2662, Int.mul_left_comm (r : Int) 2662,
    Int.mul_left_comm (r : Int) 22, Int.mul_left_comm (r : Int) 1650]
  omega

theorem initial (c r : Nat) :
    let s := state c r 0
    let D := scale c r
    U s = 4*D + 26*r ∧ W s = 4450*D + 38330*r ∧
    Z s = 22*(58528*D + 21216*r) ∧ loss c r 0 = 17*D + 480*r := by
  have k : offset (state c r 0) = 4*scale c r + 26*r := by
    change offset (advance c r (costs c r 0)) = _
    rw [offset_advance]
    simp only [costs, Int.mul_one]
  have x : (state c r 0).x = 0 := (first c r).1
  have g : (state c r 0).g = r := (first c r).2
  have d : (state c r 0).d = scale c r := by
    change scale c r * 1 = _
    rw [Int.mul_one]
  have m : mean c r 1 = 449*r := by
    simp only [mean, costs, a00, a31, Int.mul_zero, Int.zero_add]
    change (r : Int) * 449 = _
    rw [Int.mul_comm]
  have a (s : Core) : a00 s = 16*s.d + offset s + 15*s.x + 5*s.g := by
    unfold a00 offset Core.g
    omega
  simp only [U, W, Z, loss, a, k, x, g, d, m]
  omega

/-- The second component of a triangular recurrence. The factor n makes
the expression valid at n = 0 with truncated natural subtraction. -/
theorem triangular (b h : Int) (u w : Nat → Int)
    (hu : ∀ n, u (n+1) = b * u n)
    (hw : ∀ n, w (n+1) = b * w n + h * u n) (n : Nat) :
    w n = b^n * w 0 + (n : Int) * (b^(n-1) * (h*u 0)) := by
  have value (k : Nat) : u k = b^k * u 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [hu, ih, Int.pow_succ', Int.mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hw, value, ih, Int.mul_add, Int.mul_left_comm b (n : Int),
      Int.mul_left_comm h (b^n), Int.natCast_succ, Int.add_mul, Int.one_mul,
      Nat.succ_sub_one, Int.pow_succ' b n, Int.mul_assoc b (b^n)]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one, ← Int.mul_assoc b (b^n), ← Int.pow_succ' b n]
      omega

theorem transformed (c r n : Nat) :
    let s := state c r 0
    let D := scale c r
    let t := root c r
    H c r n = D^n*H c r 0 + (n : Int)*(D^(n-1)*(r*Z s)) ∧
    W (state c r n) = t^n*W s + (n : Int)*(t^(n-1)*(1650*r*U s)) := by
  exact ⟨triangular _ _ (fun j => Z (state c r j)) _ (Z_next c r) (H_next c r) n,
    triangular _ _ (fun j => U (state c r j)) (fun j => W (state c r j))
      (U_next c r) (W_next c r) n⟩

/-- Exact numerator for horizon E = n+2. Divide the right side by
2662 D^(n+1) to get 32 C_E - 3 E whenever c+r is positive. -/
theorem closed_form (c r n : Nat) :
    let D := scale c r
    let t := root c r
    2662*loss c r n =
      D^n*(2662*(17*D + 480*r)) +
      (n : Int)*(D^(n-1)*(r*(22*(58528*D + 21216*r)))) +
      (D^n - t^n)*(4450*D + 38330*r) -
      (n : Int)*(t^(n-1)*(1650*r*(4*D + 26*r))) := by
  obtain ⟨u,w,z,l⟩ := initial c r
  obtain ⟨a,b⟩ := transformed c r n
  unfold H at a
  rw [l, w, z, Int.mul_add] at a
  rw [u, w] at b
  dsimp only
  rw [Int.sub_mul]
  omega

end Routing.RareLocal
