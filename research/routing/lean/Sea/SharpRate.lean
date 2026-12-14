import Std

/-!
# One unresolved lane and a sharp queue price

A state with one uncertain lane has two compatible masks. Their
unnormalized masses are (32 p + 5 r, 5 r). A copied pair and the
two compatible redraws preserve the same odds with roles exchanged.
The integer tree checks supply the four inequalities below.
-/

namespace Routing.SharpRate

/-- If the old pair component has mass n, merge its copy with both
redraws that match the visible tests. -/
theorem merge (p r n : Nat) :
    let pair := n*(32*p) + n*(5*r)
    let single := n*(5*r)
    pair*(5*r) = single*(32*p+5*r) ∧
    pair + single = n*(32*p+10*r) := by
  dsimp only
  rw [← Nat.mul_add, Nat.mul_right_comm n]
  constructor
  · rfl
  · rw [show (10 : Nat) = 5 + 5 by decide]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega

/-- A common continuation factor, including zero, preserves the odds. -/
theorem keep (P Q U V w : Nat) (h : P*V = Q*U) :
    (w*P)*V = (w*Q)*U := by rw [Nat.mul_assoc, Nat.mul_assoc, h]

def poly (u v a b c d e f : Nat) :=
  u*(u*u*a + u*v*b + v*v*c) + v*(u*u*d + u*v*e + v*v*f)

/-- The mask weights are quadratic and the scaled charge and
potential linear. The two mixed coefficients each combine two terms. -/
theorem cubic (u v a b c d e f A B C D E F : Nat)
    (h₀ : a ≤ A) (h₁ : b + d ≤ B + D) (h₂ : c + e ≤ C + E) (h₃ : f ≤ F) :
    poly u v a b c d e f ≤ poly u v A B C D E F := by
  have x := Nat.mul_le_mul_left (u*u*u) h₀
  have y := Nat.mul_le_mul_left (u*u*v) h₁
  have z := Nat.mul_le_mul_left (u*v*v) h₂
  have w := Nat.mul_le_mul_left (v*v*v) h₃
  simp only [poly, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at x y z w ⊢
  omega

/-- For the upper bound, A is unchanged by copying. B is the signed
transient correction. The letters c and d are the copy and redraw
means of the charge. All signed quantities use a common scale. -/
theorem residual (p r a b c d freshA copyB freshB : Int)
    (step : b + a = c + freshA + copyB) :
    r*(p*c+r*d) + (p+r)*(p*a+r*freshA) + r*(p*copyB+r*freshB) +
        r*r*(c+copyB) =
    (p+r)*((p+r)*a+r*b) + r*r*(d+freshB) := by
  have h := congrArg (fun k => (p+r)*r*k) step
  dsimp only at h
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at h ⊢
  omega

end Routing.SharpRate
