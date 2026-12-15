import Sea.MultiDrift

/-!
# The loss from forcing a probe with independent exits

Use integer units with one failed resident costing K.  Success and
failure weights U i and D i may depend on the tested label i.  A common
multiple clears denominators in any fixed finite rational instance.
The fresh transition of a hold is an actual test tree.  Adding a failed
resident adds its test to the opener.  On a surprising success of this
resident the compulsory tree can be shorter.
-/

namespace Routing.ReturnProbe

open Routing.MultiDrift

variable {S I : Type}

/-- Cutting a test tree releases the remaining tests at some nodes. -/
inductive Cut : Plan I → Plan I → Prop
  | stop {t} : Cut .stop t
  | ask {j l r a b} (live : Cut l a) (dead : Cut r b) :
      Cut (.ask j l r) (.ask j a b)

private theorem slotCut (old : I → Bool) (is : List I) {p q : Plan I}
    (h : Cut p q) : Cut (Plan.slot old is p) (Plan.slot old is q) := by
  induction is generalizing p q with
  | nil => exact h
  | cons i is ih =>
    rw [Plan.slot, Plan.slot]
    cases e : old i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact .ask (ih .stop) (ih h)
    · exact .ask (ih h) (ih .stop)

/-- A new resident is expected to fail. Even its unexpected success
leaves the whole original opening batch compulsory. -/
theorem opener (old : I → Bool) (i : I) (expect : old i = false)
    (is : List I) (rest : List (List I)) :
    ∃ c, Cut c (Plan.schedule old (is :: rest)) ∧
      Plan.schedule old ((i :: is) :: rest) =
        .ask i c (Plan.schedule old (is :: rest)) := by
  refine ⟨Plan.slot old is .stop, slotCut old is .stop, ?_⟩
  simp only [Plan.schedule, Plan.slot, expect, Bool.false_eq_true, ↓reduceIte]

/-- Marks commute on distinct labels. Height counts remaining free labels. -/
structure Model (S I : Type) where
  start : S
  free : S → I → Prop
  empty : ∀ i, free start i
  mark : S → I → Bool → S
  keep : ∀ {x i j}, free x i → free x j → i ≠ j → ∀ b, free (mark x i b) j
  swap : ∀ {x i j}, free x i → free x j → i ≠ j → ∀ b c,
    mark (mark x i b) j c = mark (mark x j c) i b
  height : S → Nat
  drop : ∀ {x i}, free x i → ∀ b, height (mark x i b) < height x
  U : I → Int
  D : I → Int
  success : ∀ i, 0 < U i
  failure : ∀ i, 0 ≤ D i
  K : Int
  cost : 0 ≤ K
  C : I → Int
  odds : ∀ i, U i * C i = D i * K

namespace Model
variable (G : Model S I)

def den (i : I) := G.U i + G.D i

def mix (i : I) (a b : Int) := G.U i*a + G.D i*b

private theorem pos (i : I) : 0 < G.den i := by
  unfold den
  have := G.success i
  have := G.failure i
  omega

private theorem paid (i : I) : 0 ≤ G.C i := by
  apply Int.le_of_mul_le_mul_left _ (G.success i)
  rw [Int.mul_zero, G.odds]
  exact Int.mul_nonneg (G.failure i) G.cost

private theorem mono {i : I} {a b c d : Int} (l : a ≤ c) (r : b ≤ d) :
    G.mix i a b ≤ G.mix i c d :=
  Int.add_le_add (Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt (G.success i)))
    (Int.mul_le_mul_of_nonneg_left r (G.failure i))

private theorem scaled (i : I) (k a b : Int) :
    k * G.mix i a b = G.mix i (k*a) (k*b) := by
  simp only [mix, Int.mul_add, Int.mul_left_comm]

private theorem shift (i : I) (a b k : Int) :
    G.mix i (a+k) (b+k) = G.mix i a b + G.den i*k := by
  simp only [mix, den, Int.mul_add, Int.add_mul]
  omega

private theorem commute (i j : I) (a b c d : Int) :
    G.mix j (G.mix i a c) (G.mix i b d) =
    G.mix i (G.mix j a b) (G.mix j c d) := by
  simp only [mix, Int.mul_add, Int.mul_left_comm]
  omega

/-- Move probe i through a test j. The same charge applies on either
branch, even when the two tests have different probabilities. -/
theorem exchange {i j : I} {m : Int} {x a b l r ll lr rl rr : Int}
    (old : G.den j*x ≤ G.mix j a b)
    (live : G.mix j ll lr ≤ G.den j*l)
    (dead : G.mix j rl rr ≤ G.den j*r)
    (left : G.den i*a ≤ G.mix i ll rl + m)
    (right : G.den i*b ≤ G.mix i lr rr + m) :
    G.den i*x ≤ G.mix i l r + m := by
  apply Int.le_of_mul_le_mul_left _ (G.pos j)
  calc
    G.den j*(G.den i*x) = G.den i*(G.den j*x) := Int.mul_left_comm _ _ _
    _ ≤ G.den i*G.mix j a b :=
      Int.mul_le_mul_of_nonneg_left old (Int.le_of_lt (G.pos i))
    _ = G.mix j (G.den i*a) (G.den i*b) := G.scaled _ _ _ _
    _ ≤ G.mix j (G.mix i ll rl + m)
        (G.mix i lr rr + m) := G.mono left right
    _ = G.mix i (G.mix j ll lr) (G.mix j rl rr) + G.den j*m := by
      rw [G.shift, G.commute]
    _ ≤ G.mix i (G.den j*l) (G.den j*r) + G.den j*m :=
      Int.add_le_add (G.mono live dead) (Int.le_refl _)
    _ = _ := by rw [← G.scaled, Int.mul_add]

end Model

/-- The compulsory tree is legal and leaves i free on every path. -/
inductive Apart (G : Model S I) (i : I) : S → Plan I → Prop
  | stop {x} : Apart G i x .stop
  | ask {x j a b} (ok : G.free x j) (diff : i ≠ j)
      (left : Apart G i (G.mark x j true) a) (right : Apart G i (G.mark x j false) b) :
      Apart G i x (.ask j a b)

/-- Conditional expectation in common integer units. -/
inductive Mean (G : Model S I) (V : S → Int) : S → Plan I → Int → Prop
  | stop {x} : Mean G V x .stop (V x)
  | ask {x j l r a b w} (live : Mean G V (G.mark x j true) l a)
      (dead : Mean G V (G.mark x j false) r b)
      (eq : G.den j*w = G.mix j a b) : Mean G V x (.ask j l r) w

/-- One-sided evaluation permits releasing the controller at any node. -/
inductive Cover (G : Model S I) (V : S → Int) : S → Plan I → Int → Prop
  | stop {x} : Cover G V x .stop (V x)
  | ask {x j l r a b w} (live : Cover G V (G.mark x j true) l a)
      (dead : Cover G V (G.mark x j false) r b)
      (le : G.mix j a b ≤ G.den j*w) : Cover G V x (.ask j l r) w

def Probe (G : Model S I) (V : S → Int) : Prop :=
  ∀ x i, G.free x i →
    G.mix i (V (G.mark x i true)) (V (G.mark x i false)) ≤ G.den i*V x

/-- A common upper bound on the numerator of the probe loss for i. -/
def Cap (G : Model S I) (V : S → Int) (i : I) (m : Int) : Prop :=
  ∀ x, G.free x i → G.den i*V x ≤
    G.mix i (V (G.mark x i true)) (V (G.mark x i false)) + m

def Bound (G : Model S I) (V : S → Int) : Prop :=
  ∀ i, Cap G V i (G.den i*G.C i)

variable {m : Int} {G : Model S I} {V : S → Int} {x : S} {i : I} {t c : Plan I} {a l r : Int}

private theorem Mean.cover (ev : Mean G V x t a) : Cover G V x t a := by
  induction ev with
  | stop => exact .stop
  | ask _ _ eq left right => exact .ask left right (by omega)

private theorem Mean.unique {b : Int} (ev : Mean G V x t a) (other : Mean G V x t b) :
    a = b := by
  induction ev generalizing b with
  | stop => cases other; rfl
  | @ask x j _ _ _ _ _ _ _ eq left right =>
    cases other with
    | ask live dead eq' =>
      rw [left live, right dead, ← eq'] at eq
      exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (G.pos j)) eq

private theorem optional (test : Probe G V) (h : Apart G i x t) (free : G.free x i) :
    Cover G V (G.mark x i true) t (V (G.mark x i true)) := by
  induction h with
  | stop => exact .stop
  | @ask x j a b ok diff _ _ left right =>
    have u := left (G.keep ok free (Ne.symm diff) true)
    have v := right (G.keep ok free (Ne.symm diff) false)
    rw [← G.swap free ok diff] at u v
    exact .ask u v (test _ _ (G.keep free ok diff true))

/-- A cut can only increase the expected value when all probes have
nonnegative loss. The comparison is conditional on one extra live mark. -/
theorem Cover.extend (test : Probe G V) (h : Apart G i x t) (free : G.free x i)
    (cut : Cut c t) (live : Cover G V (G.mark x i true) c l) :
    Cover G V (G.mark x i true) t l := by
  induction h generalizing c l with
  | stop => cases cut; exact live
  | @ask x j a b ok diff hl hr left right =>
    cases cut with
    | stop =>
      cases live
      exact optional test (.ask ok diff hl hr) free
    | ask lc rc =>
      cases live with
      | ask u v le =>
        rw [G.swap free ok diff] at u v
        have L := left (G.keep ok free (Ne.symm diff) true) lc u
        have R := right (G.keep ok free (Ne.symm diff) false) rc v
        rw [← G.swap free ok diff] at L R
        exact .ask L R le

/-- Push the extra probe past every compulsory test to the leaves. -/
theorem transport (bound : Cap G V i m) (h : Apart G i x t) (free : G.free x i)
    (ev : Mean G V x t a) (live : Cover G V (G.mark x i true) t l)
    (dead : Cover G V (G.mark x i false) t r) :
    G.den i*a ≤ G.mix i l r + m := by
  induction h generalizing a l r with
  | stop =>
    cases ev
    cases live
    cases dead
    exact bound _ free
  | ask ok diff _ _ left right =>
    cases ev with
    | ask u v eq =>
      cases live with
      | ask ll lr le =>
        cases dead with
        | ask rl rr re =>
          rw [G.swap free ok diff] at ll lr rl rr
          exact G.exchange (by omega) le re
            (left (G.keep ok free (Ne.symm diff) true) u ll rl)
            (right (G.keep ok free (Ne.symm diff) false) v lr rr)

/-- Force an additional resident in the first batch, stopping after
that batch on its success. A cut may omit even fewer tests. -/
theorem force (test : Probe G V) (bound : Cap G V i m) (h : Apart G i x t)
    (free : G.free x i) (ev : Mean G V x t a) (cut : Cut c t)
    (forced : Mean G V x (.ask i c t) r) : a ≤ r + m / G.den i := by
  cases forced with
  | ask live dead eq =>
    have h := transport bound h free ev (live.cover.extend test h free cut) dead.cover
    rw [← eq] at h
    have le : a - r ≤ m / G.den i := by
      rw [Int.le_ediv_iff_mul_le (G.pos i), Int.mul_comm, Int.mul_sub]
      omega
    omega

/-- A hold specifies its copy reward and its fresh tree. Only the
closure properties of the menu are needed. A live mark can be ignored.
A new failed resident costs K and joins the compulsory opener. -/
structure Menu (G : Model S I) where
  hold : S → Int → Plan I → Prop
  reuse : ∀ {x i z t}, G.free x i → hold x z t →
    hold (G.mark x i true) z t ∧ Apart G i G.start t ∧
    ∃ c, Cut c t ∧ hold (G.mark x i false) (z-G.K) (.ask i c t)
  num : Int
  den : Int
  positive : 0 < den
  lower : 0 ≤ num
  upper : num ≤ den

/-- One round with continuation V and optimal value W. Discount only
the continuation of a hold by num / den. Probes consume no rounds. -/
structure Step (M : Menu G) (V W : S → Int) : Prop where
  test : Probe G W
  hold : ∀ {x z t}, M.hold x z t →
    ∃ a, Mean G V G.start t a ∧ M.den*z + M.num*a ≤ M.den*W x
  best : ∀ x,
    (∃ j, G.free x j ∧
      G.den j*W x ≤ G.mix j (W (G.mark x j true)) (W (G.mark x j false))) ∨
    (∃ z t a, M.hold x z t ∧ Mean G V G.start t a ∧
      M.den*W x ≤ M.den*z + M.num*a)

variable {M : Menu G} {W : S → Int}

/-- At an optimal hold there is no loss on success. Failure costs at
most one resident plus the old probe bound, discounted once. -/
theorem Step.branches (step : Step M V W) (test : Probe G V) (bound : Cap G V i m)
    {z : Int} (free : G.free x i) (ok : M.hold x z t) (ev : Mean G V G.start t a)
    (best : M.den*W x ≤ M.den*z + M.num*a) :
    W x ≤ W (G.mark x i true) ∧
    M.den*W x ≤ M.den*(W (G.mark x i false) + G.K) + M.num*(m / G.den i) := by
  obtain ⟨same, apart, c, cut, extra⟩ := M.reuse free ok
  obtain ⟨w, live, up⟩ := step.hold same
  obtain ⟨y, dead, down⟩ := step.hold extra
  rw [ev.unique live] at best
  constructor
  · exact Int.le_of_mul_le_mul_left (Int.le_trans best up) M.positive
  · have h := Int.mul_le_mul_of_nonneg_left
      (force test bound apart (G.empty i) live cut dead) M.lower
    rw [Int.mul_add] at h
    rw [Int.mul_sub] at down
    rw [Int.mul_add]
    omega

private theorem charge {c : Int} (live : W x ≤ W (G.mark x i true))
    (dead : W x ≤ W (G.mark x i false) + G.K + c) :
    G.den i*W x ≤ G.mix i (W (G.mark x i true)) (W (G.mark x i false)) +
      G.D i*(G.K+c) := by
  have good := Int.mul_le_mul_of_nonneg_left live (Int.le_of_lt (G.success i))
  have bad := Int.mul_le_mul_of_nonneg_left dead (G.failure i)
  rw [Int.mul_add, Int.mul_add] at bad
  rw [Int.mul_add (G.D i)]
  simp only [Model.den, Model.mix, Int.add_mul]
  omega

/-- Induction on remaining free labels. An optimal probe either is i
or can be interchanged with i. Only an optimal hold needs the round
induction hypothesis. -/
theorem Step.propagate (step : Step M V W) (test : Probe G V) (bound : Cap G V i m)
    (nonneg : 0 ≤ m) : Cap G W i (G.D i*(G.K + m / G.den i)) := by
  have pos := Int.add_nonneg G.cost (Int.ediv_nonneg nonneg (Int.le_of_lt (G.pos i)))
  suffices ∀ n x, G.height x < n → G.free x i →
      G.den i*W x ≤ G.mix i (W (G.mark x i true)) (W (G.mark x i false)) +
        G.D i*(G.K + m / G.den i) from
    fun x => this (G.height x + 1) x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro x hx; omega
  | succ n ih =>
    intro x hx free
    rcases step.best x with ⟨j, ok, best⟩ | ⟨z, t, a, ok, ev, best⟩
    · by_cases diff : i = j
      · subst j
        have := Int.mul_nonneg (G.failure i) pos
        omega
      · have live := step.test _ _ (G.keep free ok diff true)
        have dead := step.test _ _ (G.keep free ok diff false)
        simp only [G.swap free ok diff] at live dead
        have lt := G.drop ok true
        have rt := G.drop ok false
        exact G.exchange best live dead
          (ih _ (by omega) (G.keep ok free (Ne.symm diff) true))
          (ih _ (by omega) (G.keep ok free (Ne.symm diff) false))
    · obtain ⟨live, dead⟩ := step.branches test bound free ok ev best
      apply charge live
      apply Int.le_of_mul_le_mul_left _ M.positive
      have := Int.mul_le_mul_of_nonneg_right M.upper
        (Int.ediv_nonneg nonneg (Int.le_of_lt (G.pos i)))
      rw [Int.mul_add]
      omega

/-- The odds bound is preserved by one round. -/
theorem Step.preserve (step : Step M V W) (test : Probe G V) (bound : Bound G V) :
    Bound G W := by
  intro i
  have h := step.propagate test (bound i)
    (Int.mul_nonneg (Int.le_of_lt (G.pos i)) (G.paid i))
  rw [Int.mul_ediv_cancel_left _ (Int.ne_of_gt (G.pos i)), Int.mul_add, ← G.odds,
    ← Int.add_mul] at h
  exact h

private def gap (G : Model S I) (V : S → Int) (i : I) (x : S) :=
  G.den i*V x - G.mix i (V (G.mark x i true)) (V (G.mark x i false))

private theorem maximum (G : Model S I) (V : S → Int) (i : I) (xs : List S) :
    ∃ x, G.free x i ∧ ∀ y ∈ xs, G.free y i → gap G V i y ≤ gap G V i x := by
  induction xs with
  | nil => exact ⟨G.start, G.empty i, by simp⟩
  | cons z xs ih =>
    obtain ⟨x, free, high⟩ := ih
    by_cases hz : G.free z i ∧ gap G V i x < gap G V i z
    · refine ⟨z, hz.1, ?_⟩
      intro y hy fy
      rcases List.mem_cons.mp hy with rfl | tail
      · exact Int.le_refl _
      · exact Int.le_trans (high _ tail fy) (Int.le_of_lt hz.2)
    · refine ⟨x, free, ?_⟩
      intro y hy fy
      rcases List.mem_cons.mp hy with rfl | tail
      · exact Int.le_of_not_gt fun gt => hz ⟨fy, gt⟩
      · exact high _ tail fy

/-- For a stationary bias subtract the average gain from every hold
reward. A maximizer of the loss exists on the finite state space. -/
theorem Step.stationary (fixed : Step M V V) (states : List S)
    (all : ∀ x, x ∈ states) : Bound G V := by
  intro i
  obtain ⟨x, free, high⟩ := maximum G V i states
  let m := gap G V i x
  have pos : 0 ≤ m := by
    have := fixed.test x i free
    unfold m gap
    omega
  have cap : Cap G V i m := by
    intro y fy
    have h : gap G V i y ≤ m := high y (all y) fy
    unfold gap at h
    omega
  have le : m ≤ G.D i*(G.K + m / G.den i) := by
    have h := fixed.propagate fixed.test cap pos x free
    change gap G V i x ≤ _
    unfold gap
    omega
  have quotient : m / G.den i ≤ G.C i := by
    have h := Int.ediv_mul_le m (Int.ne_of_gt (G.pos i))
    rw [Int.mul_comm] at h
    change (G.U i + G.D i) * (m / G.den i) ≤ m at h
    rw [Int.add_mul] at h
    apply Int.le_of_mul_le_mul_left _ (G.success i)
    rw [G.odds]
    rw [Int.mul_add] at le
    omega
  have hi := Int.mul_le_mul_of_nonneg_left
    (Int.add_le_add (Int.le_refl G.K) quotient) (G.failure i)
  have price := Int.le_trans le hi
  rw [Int.mul_add, ← G.odds, ← Int.add_mul] at price
  intro y fy
  exact Int.le_trans (cap _ fy) (Int.add_le_add (Int.le_refl _) price)

/-- Finite backward recursion, starting from the zero terminal reward. -/
inductive Rounds (M : Menu G) : Nat → (S → Int) → Prop
  | zero : Rounds M 0 (fun _ => 0)
  | next {n V W} (prev : Rounds M n V) (step : Step M V W) : Rounds M (n+1) W

variable {n : Nat}

theorem Rounds.bounds (run : Rounds M n V) : Probe G V ∧ Bound G V := by
  induction run with
  | zero =>
    constructor
    · intro x i _
      simp [Model.mix]
    · intro i x _
      simpa [Model.mix] using Int.mul_nonneg (Int.le_of_lt (G.pos i)) (G.paid i)
  | next _ step ih => exact ⟨step.test, step.preserve ih.1 ih.2⟩

/-- The expected loss lies between zero and D i / U i resident costs,
after clearing the probability denominator and the success weight. -/
theorem Rounds.loss (run : Rounds M n V) (x : S) (i : I) (free : G.free x i) :
    let loss := G.den i*V x - G.mix i (V (G.mark x i true)) (V (G.mark x i false))
    0 ≤ loss ∧ G.U i*loss ≤ G.den i*(G.D i*G.K) := by
  obtain ⟨test, bound⟩ := run.bounds
  have lo := test x i free
  have hi := bound i x free
  dsimp only
  constructor
  · omega
  · rw [← G.odds i, Int.mul_left_comm]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt (G.success i))

end Routing.ReturnProbe
