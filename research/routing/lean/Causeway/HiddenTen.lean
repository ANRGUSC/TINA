import Std

/-!
# Three supporting lines without a redraw announcement

Two sources, three independent fair exits, ten slots. All frequencies
have one common integer scale n. x counts excess marks, B omissions,
e additional post-opener omissions per epoch, and w,u,z are the three
conditional probabilities of testing the final label. y and f are the
rates of deliveries and failed exits. An extra rejection only adds cost.
-/

namespace Routing.HiddenTen

variable {n w u z e x B y f : Int}

/-- Every all-resident entry forces a full opener. Otherwise a copy
entered with two resident failures forces a test on indistinguishable
fresh histories unless all nine later service opportunities are lost. -/
theorem shadow {D L e₂ : Int} (dead : 8*D = z) (two : 8*L = 2*u + z)
    (hidden : 9*(D+L) ≤ 9*z + e₂) (charge : e₂ ≤ e) :
    9*u ≤ 27*z + 4*e := by omega

/-- The three affine bounds on excess marks result from successively
using the forced test, the cap on u, and both caps. -/
theorem marks (extra : 4*x ≤ w+2*u+z) (full : z ≤ 8*w)
    (forced : 9*u ≤ 27*z + 4*e) (one : u ≤ n) (two : z ≤ n) (pos : 0 ≤ e) :
    4*x ≤ 57*(w+8*e) ∧ 4*x ≤ 2*n+9*(w+8*e) ∧ 4*x ≤ 3*n+(w+8*e) := by
  omega

/-- All three lines hold simultaneously, even if x is negative. -/
theorem supports (extra : 4*x ≤ w+2*u+z) (full : z ≤ 8*w)
    (forced : 9*u ≤ 27*z + 4*e) (one : u ≤ n) (two : z ≤ n) (pos : 0 ≤ e)
    (omissions : 8*x + w + 8*e ≤ 80*B)
    (service : y+B = f) (fail : 2*f = 2*n+x) :
    114*y ≤ 91*f+23*n ∧ 360*y ≤ 284*f+77*n ∧ 80*y ≤ 56*f+27*n := by
  obtain ⟨a,b,c⟩ := marks extra full forced one two pos
  omega

/-- A line valid with every flag revealed after the opening. -/
theorem relaxed (extra : 4*x ≤ w+2*u+z) (full : z ≤ 8*w)
    (one : u ≤ n) (pos : 0 ≤ w)
    (omissions : 8*x + w ≤ 80*B) (service : y+B = f) (fail : 2*f = 2*n+x) :
    360*y ≤ 284*f+77*n ∧ 5*y ≤ 4*f+n := by
  omega

/-- When all prefixes are tested and the omission charge is exact,
eliminate x = 2(f-n) and B = f-y from the two count equations. -/
def Row (n w u z y f : Int) : Prop :=
  8*(f-n) = w+2*u+z ∧ 80*(f-y) = 16*(f-n)+w

theorem fixed (row : Row n 0 0 0 y f) :
    y = n ∧ f = n ∧ 114*y = 91*f+23*n := by
  unfold Row at row
  omega

/-- Trigger the last test on a mixed pair. On two failures use it
exactly on the histories forced by indistinguishability. -/
theorem mixed (row : Row n w n z y f) (opener : 8*w = z) (forced : 9*n = 27*z) :
    24*w = n ∧ 3*z = n ∧ 384*y = 475*n ∧ 64*f = 83*n ∧
    114*y = 91*f+23*n ∧ 360*y = 284*f+77*n := by
  unfold Row at row
  omega

theorem either_failure (row : Row n w n n y f) (opener : 8*w = n) :
    640*y = 839*n ∧ 64*f = 89*n ∧
    360*y = 284*f+77*n ∧ 80*y = 56*f+27*n := by
  unfold Row at row
  omega

theorem search (row : Row n w n n y f) (opener : 8*w = 6*n+w) :
    8*y = 11*n ∧ 56*f = 83*n ∧ 80*y = 56*f+27*n := by
  unfold Row at row
  omega

/-- Any nonnegative mixture of two tight rows keeps their common line.
The masses can be arbitrary integer numerators of rational weights. -/
theorem interpolate {a b c i j y₁ y₂ f₁ f₂ : Int}
    (left : a*y₁ = b*f₁+c*n) (right : a*y₂ = b*f₂+c*n) :
    a*(i*y₁+j*y₂) = b*(i*f₁+j*f₂)+c*((i+j)*n) := by
  rw [Int.mul_add, Int.mul_left_comm a i, Int.mul_left_comm a j, left, right]
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm,
    Int.add_assoc, Int.add_left_comm, Int.add_comm]

theorem floor_five_quarters (line : 360*y ≤ 284*f+77*n) (floor : 5*n ≤ 4*y) :
    1083*y ≤ 355*(2*y+f) := by omega

/-- Choose the mixed-trigger policy with probability 117/142 and
the either-failure policy otherwise. -/
theorem at_five_quarters {y₁ y₂ f₁ f₂ : Int}
    (a : 384*y₁ = 475*n) (b : 64*f₁ = 83*n)
    (c : 640*y₂ = 839*n) (d : 64*f₂ = 89*n) :
    let Y := 117*y₁+25*y₂
    let F := 117*f₁+25*f₂
    4*Y = 5*(142*n) ∧ 355*(2*Y+F) = 1083*Y := by
  dsimp only
  have Y : 4*(117*y₁+25*y₂) = 5*(142*n) := by
    apply Int.eq_of_mul_eq_mul_left (show (160 : Int) ≠ 0 by decide)
    rw [← Int.mul_assoc, Int.mul_add,
      show (160*4 : Int)*(117*y₁) = 195*(384*y₁) by simp only [← Int.mul_assoc]; rfl,
      Int.mul_left_comm (160*4) 25, a]
    change 195*(475*n)+25*(640*y₂) = _
    rw [c, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul]
    simp only [← Int.mul_assoc]
    rfl
  have F : 2*(117*f₁+25*f₂) = 373*n := by
    apply Int.eq_of_mul_eq_mul_left (show (32 : Int) ≠ 0 by decide)
    change (32 : Int)*(2*(117*f₁+25*f₂)) = _
    rw [← Int.mul_assoc, Int.mul_add, Int.mul_left_comm (32*2) 117,
      Int.mul_left_comm (32*2) 25]
    change 117*(64*f₁)+25*(64*f₂) = _
    rw [b, d, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul, ← Int.mul_assoc]
    rfl
  refine ⟨Y, ?_⟩
  suffices ∀ Y F : Int, 4*Y = 5*(142*n) → 2*F = 373*n → 355*(2*Y+F) = 1083*Y from
    this _ _ Y F
  clear Y F a b c d
  intro _ _ h k
  omega

theorem floor_six_fifths (line : 114*y ≤ 91*f+23*n) (floor : 6*n ≤ 5*y) :
    1661*y ≤ 546*(2*y+f) := by omega

theorem at_six_fifths (a : 384*y = 475*n) (b : 64*f = 83*n) :
    let Y := 71*n + 384*y
    let F := 71*n + 384*f
    5*Y = 6*(455*n) ∧ 546*(2*Y+F) = 1661*Y := by
  dsimp only
  omega

/-- On an announced redraw the mixed-trigger rule can stop at two
failures, even after a previous history with a known live vacancy. -/
theorem announced (row : Row n 0 n 0 y f) :
    5*y = 6*n ∧ 4*f = 5*n ∧ 24*(2*y+f) = 73*y := by
  unfold Row at row
  omega

theorem announced_floor (line : 5*y ≤ 4*f+n) (floor : 6*n ≤ 5*y) :
    73*y ≤ 24*(2*y+f) := by omega

/-- At six fifths the ratio drops by exactly 1/2184. -/
theorem flag_gap : 4*1661 = 91*73 + 1 ∧ 4*546 = 2184 ∧ 91*24 = 2184 := by
  decide

end Routing.HiddenTen
