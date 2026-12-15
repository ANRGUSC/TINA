import Std

/-!
# The cost of completing an opening without an announcement

All inequalities are in common integer units. The fresh means of a
hold have the same scale as the copy rewards. U,D give the probability
weights, K is one failed transmission and C its odds allowance.
-/
namespace Routing.ReturnFlag

variable {U D K C p n : Int}

private theorem times {u x y : Int} (h : x ≤ y) (pos : 0 ≤ u) :
    u*x ≤ u*y := Int.mul_le_mul_of_nonneg_left h pos

/-- Pay C at most once for each omitted working label. -/
inductive Batch (C : Int) : Int → Int → Int → Prop where
  | stop (x) : Batch C 0 x x
  | next {x y z n} (loss : y ≤ x) (price : x ≤ y+C) (more : Batch C n y z) :
      Batch C (n+1) x z

theorem Batch.sum {x z : Int} (h : Batch C n x z) :
    z ≤ x ∧ x ≤ z+n*C := by
  induction h with
  | stop => simp
  | next _ _ _ ih =>
    rw [Int.add_mul, Int.one_mul]
    omega

/-- A disagreement releases all later tests. Only the agreeing mass
p pays for the extension. The common contribution x can be signed. -/
theorem silent {x v w a b : Int} (batch : Batch C n v w) (mass : 0 ≤ p)
    (flagged : a = x+p*v) (hidden : b = x+p*w) :
    0 ≤ a-b ∧ a-b ≤ p*(n*C) := by
  have h := times batch.sum.2 mass
  rw [Int.mul_add] at h
  have := times batch.sum.1 mass
  omega

/-- Turning the delayed set into opening tests improves copy service
by n slots. Here L is the per-delivery reward and b the epoch size. -/
theorem advance {L b x z a a' : Int} (batch : Batch C n x z)
    (length : 0 ≤ n) (slots : 0 < b)
    (gain : b*(a'-a) = n*L) (cut : b*C ≤ L) :
    a+x ≤ a'+z := by
  have h := times cut length
  have t := times batch.sum.2 (Int.le_of_lt slots)
  rw [Int.mul_add] at t
  rw [Int.mul_left_comm n b C] at h
  apply Int.le_of_mul_le_mul_left _ slots
  rw [Int.mul_sub] at gain
  rw [Int.mul_add, Int.mul_add]
  omega

/-- An unresolved rank increase would strictly improve a saturated
hold at a sufficiently high reward. The new bit is forced into the next
fresh opening on both branches. x is the value of holding now. -/
theorem extend {L x live dead : Int} (u : 0 < U) (d : 0 ≤ D)
    (yes : x+L ≤ live+C) (no : x ≤ dead+K+C)
    (cut : D*K+(U+D)*C < U*L) :
    (U+D)*x < U*live+D*dead := by
  have h := times yes (Int.le_of_lt u)
  have j := times no d
  simp only [Int.add_mul, Int.mul_add] at h j cut ⊢
  omega

/-- Averaging the charges over branches of successive redraw intervals. -/
inductive Mean (a : Int) : Int → Int → Prop where
  | leaf {x y} (cost : x ≤ a*y) : Mean a x y
  | join {u v x y s t m n} (hu : 0 ≤ u) (hv : 0 ≤ v)
      (tot : 0 < u+v) (left : Mean a x y) (right : Mean a s t)
      (charge : (u+v)*m = u*x+v*s) (budget : (u+v)*n = u*y+v*t) :
      Mean a m n

theorem Mean.sum {x y : Int} (h : Mean a x y) : x ≤ a*y := by
  induction h with
  | leaf cost => exact cost
  | @join u v x y s t m n hu hv pos _ _ charge budget left right =>
    apply Int.le_of_mul_le_mul_left _ pos
    rw [charge, Int.mul_left_comm _ a, budget, Int.mul_add,
        Int.mul_left_comm a u, Int.mul_left_comm a v]
    exact Int.add_le_add (times left hu) (times right hv)

/-- z is a probability mass scale. With C/K = D/U the supermartingale
estimate D*m ≤ (U+D)*z gives a support loss at most (U+D)*K/U. -/
theorem constant {m z loss : Int} (u : 0 < U) (k : 0 ≤ K) (odds : U*C = D*K)
    (h : Mean C loss m) (budget : D*m ≤ (U+D)*z) :
    U*loss ≤ (U+D)*z*K := by
  have t := times h.sum (Int.le_of_lt u)
  rw [← Int.mul_assoc, odds, Int.mul_right_comm] at t
  exact Int.le_trans t (Int.mul_le_mul_of_nonneg_right budget k)

/-- Compare prices directly at the same positive floor. Let h and g be
the two optimal scores at a slope exposing the hidden floor. All rewards
are expressed on the same common scale. -/
theorem floor {L y h g flagCost queueCost allowance : Int}
    (support : h ≤ g+allowance)
    (upper : L*y ≤ h+flagCost) (lower : L*y = g+queueCost) :
    queueCost ≤ flagCost+allowance := by omega

/-- The correlated three-label witness. The charge at an untested C,
or the minimum after two future flags, covers the non-tight alternative.
Common probability denominator n. The two events have mass a and b. -/
theorem trigger {a b n : Int} (pos : 0 < n) (quiet : n ≤ 8*a)
    (two : 7*b ≥ 4*n) :
    3*n < 35*a ∧ 48*n < 125*b := by omega

/-- The penalty mass per 32 flags is at least 3/160, in the limit.
The adjusted support is bounded by the explicit policy score. -/
theorem separation {score charge scale : Int}
    (bound : 5120*(score+charge) ≤ 11403*scale)
    (allocation : 3*scale ≤ 160*32*charge) :
    128*score ≤ 285*scale := by omega

end Routing.ReturnFlag
