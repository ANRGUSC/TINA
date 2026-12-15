import Std

/-!
# Product tests stopped adaptively

For common success and failure weights U,D put T = U+D, q = D/T.
A node carries an integer z proportional to q^F, where F counts all
failures so far. Child probabilities, attenuation and expectations
are specified by integer equalities with cleared denominators.
-/

namespace Routing.ReturnMass

structure Law where
  U : Int
  D : Int
  live : 0 < U
  fail : 0 < D

namespace Law

variable (B : Law)

def T := B.U + B.D
def keep := B.U*B.T + B.D*B.D

private theorem pos : 0 < B.T := by
  unfold T
  have := B.live
  have := B.fail
  omega

/-- The expected attenuation in one test is 1 - s*q. -/
theorem factor : B.keep = B.T*B.T - B.U*B.D := by
  simp only [keep, T, Int.add_mul, Int.mul_add, Int.mul_comm]
  omega

private theorem decrease {z f : Int} (hz : 0 ≤ z) (eq : B.T*f = B.D*z) :
    0 ≤ f ∧ f ≤ z := by
  have lo := Int.mul_nonneg (Int.le_of_lt B.fail) hz
  have hi := Int.mul_nonneg (Int.le_of_lt B.live) hz
  constructor
  · apply Int.le_of_mul_le_mul_left _ B.pos
    rw [Int.mul_zero, eq]
    exact lo
  · apply Int.le_of_mul_le_mul_left _ B.pos
    rw [eq, T, Int.add_mul]
    omega

private theorem one {l z f : Int} (hl : 0 ≤ l) (hz : 0 ≤ z) (eq : B.T*f = B.D*z) :
    B.U*(z*(B.D*(l+1)+B.T)) + B.D*(f*(B.D*l+B.T)) ≤ B.T*(z*(B.D*l+B.T)) := by
  have h := Int.mul_le_mul_of_nonneg_right (B.decrease hz eq).2
    (Int.mul_nonneg (Int.le_of_lt B.fail) (Int.mul_nonneg (Int.le_of_lt B.fail) hl))
  have e := congrArg (fun w => B.D*w) eq
  simp only [T, Int.mul_add, Int.add_mul, Int.mul_one, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm] at h e ⊢
  omega

/-- Scaled score and bias comparisons at a hold. K is the cost of
one resident, and a is the per-delivery reward in the same units. -/
theorem score {l f K a V g : Int} (hl : 0 ≤ l) (cost : 0 ≤ K)
    (lower : -(B.U*a + B.T*K)*f ≤ B.U*V)
    (upper : V ≤ a*l - K*f - g) :
    B.U*g ≤ B.U*a*l + (B.U*a + B.D*K)*f ∧
    B.U*g ≤ (B.U*a + B.D*K)*(f+l) := by
  have high := Int.mul_le_mul_of_nonneg_left upper (Int.le_of_lt B.live)
  have pad := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt B.fail) cost) hl
  simp only [T, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_sub, Int.mul_assoc]
    at high lower pad ⊢
  omega

end Law

/-- A finite tree with at least k further tests on every branch,
starting with l live marks and current attenuation z. Its terminal
means are m for the attenuation and a for attenuation times live count. -/
inductive Tree (B : Law) : Nat → Int → Int → Int → Int → Prop
  | stop {l z} : Tree B 0 l z z (z*l)
  | ask {k l z f b c x y m a}
      (split : B.T*f = B.D*z)
      (live : Tree B (k-1) (l+1) z b x)
      (dead : Tree B (k-1) l f c y)
      (mass : B.T*m = B.U*b + B.D*c)
      (value : B.T*a = B.U*x + B.D*y) :
      Tree B k l z m a

namespace Tree

variable {B : Law} {k : Nat} {l z m a : Int}

/-- q^F (L + 1/q) is a supermartingale. -/
theorem potential (run : Tree B k l z m a) (hl : 0 ≤ l) (hz : 0 ≤ z) :
    B.D*a + B.T*m ≤ z*(B.D*l+B.T) := by
  induction run with
  | stop =>
    simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.le_refl]
  | @ask k l z f b c x y m a split _ _ mass value left right =>
    have both := Int.add_le_add
      (Int.mul_le_mul_of_nonneg_left (left (by omega) hz) (Int.le_of_lt B.live))
      (Int.mul_le_mul_of_nonneg_left (right hl (B.decrease hz split).1) (Int.le_of_lt B.fail))
    apply Int.le_of_mul_le_mul_left _ B.pos
    apply Int.le_trans _ (Int.le_trans both (B.one hl hz split))
    rw [Int.mul_add, Int.mul_left_comm _ B.D, value, mass]
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega

private theorem range (run : Tree B k l z m a) (hz : 0 ≤ z) : 0 ≤ m ∧ m ≤ z := by
  induction run with
  | stop => exact ⟨hz, Int.le_refl _⟩
  | ask split _ _ mass _ left right =>
    obtain ⟨lo, hi⟩ := B.decrease hz split
    obtain ⟨l, u⟩ := left hz
    obtain ⟨r, v⟩ := right lo
    constructor
    · apply Int.le_of_mul_le_mul_left _ B.pos
      rw [Int.mul_zero, mass]
      exact Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt B.live) l)
        (Int.mul_nonneg (Int.le_of_lt B.fail) r)
    · apply Int.le_of_mul_le_mul_left _ B.pos
      rw [mass, Law.T, Int.add_mul]
      exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt B.live))
        (Int.mul_le_mul_of_nonneg_left (Int.le_trans v hi) (Int.le_of_lt B.fail))

/-- Starting empty, E[q^F L] ≤ 1/q, regardless of stopping. -/
theorem live (run : Tree B k 0 z m a) (hz : 0 ≤ z) :
    B.D*a ≤ B.T*z := by
  have h := run.potential (Int.le_refl _) hz
  rw [Int.mul_zero, Int.zero_add, Int.mul_comm z] at h
  have := Int.mul_nonneg (Int.le_of_lt B.pos) (run.range hz).1
  omega

/-- At least k fresh tests imply E[q^F] ≤ (1-s*q)^k from empty. -/
theorem attenuation (run : Tree B k l z m a) (hz : 0 ≤ z) :
    (B.T*B.T)^k*m ≤ B.keep^k*z := by
  induction run with
  | stop => simp
  | @ask k l z f b c x y m a split live dead mass value left right =>
    cases k with
    | zero =>
      simpa using (Tree.range (k := 0) (.ask split live dead mass value) hz).2
    | succ k =>
      have both := Int.add_le_add
        (Int.mul_le_mul_of_nonneg_left (left hz) (Int.le_of_lt B.live))
        (Int.mul_le_mul_of_nonneg_left (right (B.decrease hz split).1) (Int.le_of_lt B.fail))
      have step := Int.mul_le_mul_of_nonneg_left both (Int.le_of_lt B.pos)
      have weigh : B.T*(B.U*z+B.D*f) = B.keep*z := by
        rw [Int.mul_add, Int.mul_left_comm B.T B.D, split, Law.keep, Int.add_mul,
          Int.mul_left_comm B.T B.U, Int.mul_assoc, Int.mul_assoc]
      rw [Int.pow_succ, Int.pow_succ, Int.mul_assoc,
        Int.mul_assoc B.T, mass, Int.mul_assoc (B.keep^k), ← weigh]
      simp only [Nat.succ_sub_one, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm,
        Int.mul_left_comm] at step ⊢
      exact step

end Tree
end Routing.ReturnMass
