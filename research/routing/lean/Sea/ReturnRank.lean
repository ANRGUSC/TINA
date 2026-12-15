import Sea.ReturnCompare

/-!
# A saved retry pays for additional tests

The old and replacement schedules can share a test prefix. At the end
of the prefix the old probes have nonnegative loss. Every new probe
costs at most its own odds. The budget can depend on the outcomes of
the opening tests. A later probe can commit further tests only on
one outcome.
-/

namespace Routing.ReturnRank

open Routing.MultiDrift (Plan)
open Routing.ReturnProbe
open Routing.ReturnCompare (Marks)

variable {S I : Type} {G : Model S I} {M : Menu G} {V W : S → Int}
variable {x y : S} {i : I} {t c : Plan I} {a b z k : Int}

private theorem pos (G : Model S I) (i : I) : 0 < G.den i := by
  unfold Model.den
  have := G.success i
  have := G.failure i
  omega

private theorem mix {i : I} {x y l r u v p q k : Int}
    (best : G.den i*x ≤ G.mix i l r) (other : G.mix i u v ≤ G.den i*y)
    (left : l ≤ u+p) (right : r ≤ v+q) (budget : G.mix i p q ≤ G.den i*k) :
    x ≤ y+k := by
  apply Int.le_of_mul_le_mul_left _ (pos G i)
  have h := Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left left (Int.le_of_lt (G.success i)))
    (Int.mul_le_mul_of_nonneg_left right (G.failure i))
  simp only [Model.mix, Int.mul_add] at best other budget h ⊢
  omega

private theorem plain {i : I} {x y l r u v : Int}
    (best : G.den i*x ≤ G.mix i l r) (other : G.mix i u v ≤ G.den i*y)
    (left : l ≤ u) (right : r ≤ v) : x ≤ y := by
  apply Int.le_of_mul_le_mul_left _ (pos G i)
  exact Int.le_trans best (Int.le_trans (Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left left (Int.le_of_lt (G.success i)))
    (Int.mul_le_mul_of_nonneg_left right (G.failure i))) other)

/-- A budget for the expected sum of individual probe allowances. -/
inductive Batch (G : Model S I) : S → Plan I → Int → Prop
  | stop {x k} (ok : 0 ≤ k) : Batch G x .stop k
  | ask {x i l r k m} (free : G.free x i) (left : Batch G (G.mark x i true) l m)
      (right : Batch G (G.mark x i false) r m) (cost : G.C i + m ≤ k) :
      Batch G x (.ask i l r) k
  | weighted {x i l r k p q} (free : G.free x i) (left : Batch G (G.mark x i true) l p)
      (right : Batch G (G.mark x i false) r q)
      (cost : G.den i*G.C i + G.mix i p q ≤ G.den i*k) :
      Batch G x (.ask i l r) k

/-- A legal list of distinct first occurrences in a batch. -/
inductive Fresh (G : Model S I) : S → List I → Prop
  | nil {x} : Fresh G x []
  | cons {x i js} (free : G.free x i) (live : Fresh G (G.mark x i true) js)
      (dead : Fresh G (G.mark x i false) js) : Fresh G x (i :: js)

def cost (G : Model S I) : List I → Int
  | [] => 0
  | i :: js => G.C i + cost G js

/-- A second batch followed by no more new labels costs the sum of
the individual odds, even if a disagreement comes early in the slot. -/
theorem Fresh.batch {js : List I} (ok : Fresh G x js) (old : I → Bool) :
    Batch G x (Plan.slot old js .stop) (cost G js) := by
  induction ok with
  | nil => exact .stop (Int.le_refl _)
  | cons free _ _ l r =>
    simp only [Plan.slot, ite_self, cost]
    exact .ask free l r (Int.le_refl _)

private theorem total {js : List I} (same : ∀ j, G.C j = G.C i) :
    G.U i * cost G js = (G.D i * (js.length : Int))*G.K := by
  induction js with
  | nil => simp [cost]
  | cons j js ih =>
    rw [cost, same j, Int.mul_add, G.odds, ih, List.length_cons, Int.natCast_succ,
      Int.mul_add, Int.mul_one, Int.add_mul]
    omega

/-- Common odds and at most M-1 extension labels. The condition on
the failure weight is q*(M-1) ≤ 1 with denominators cleared. -/
theorem rank {js : List I} {M : Nat} (same : ∀ j, G.C j = G.C i)
    (size : js.length ≤ M-1) (limit : G.D i*((M-1 : Nat) : Int) ≤ G.den i) :
    G.U i * cost G js ≤ G.den i * G.K := by
  rw [total same]
  exact Int.mul_le_mul_of_nonneg_right
    (Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) (G.failure i)) limit) G.cost

/-- Common probability arithmetic with n = M-2. The two inequalities
are q*(1+s*n) ≤ 1 and s*q*(M-1) ≤ 1 with denominators cleared. -/
theorem gates {M : Nat} (limit : G.D i*((M-2 : Nat) : Int) ≤ G.den i) :
    G.D i * (G.den i + G.U i*((M-2 : Nat) : Int)) ≤ G.den i*G.den i ∧
    G.U i * (G.D i*((M-1 : Nat) : Int)) ≤ G.den i*G.den i := by
  have u := Int.le_of_lt (G.success i)
  have d := G.failure i
  have h := Int.mul_le_mul_of_nonneg_left limit u
  have size := Int.mul_le_mul_of_nonneg_left
    (show ((M-1 : Nat) : Int) ≤ ((M-2 : Nat) : Int)+1 by omega) d
  rw [Int.mul_add, Int.mul_one] at size
  have extra := Int.mul_le_mul_of_nonneg_left
    (show G.D i*((M-1 : Nat) : Int) ≤ G.den i + G.D i by omega) u
  have pad := Int.mul_nonneg d d
  simp only [Model.den, Int.mul_add, Int.add_mul, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm] at extra h ⊢
  omega

/-- A mismatching resident can still force a simultaneous extra test.
At rank at least four this costs at most one retry, since q ≤ 1/2. -/
theorem extra {M : Nat} (large : 4 ≤ M)
    (limit : G.D i*((M-2 : Nat) : Int) ≤ G.den i) : G.C i ≤ G.K := by
  have twice := Int.mul_le_mul_of_nonneg_left
    (show (2 : Int) ≤ ((M-2 : Nat) : Int) by omega) (G.failure i)
  rw [Int.mul_comm (G.D i) 2] at twice
  unfold Model.den at limit
  apply Int.le_of_mul_le_mul_left _ (G.success i)
  rw [G.odds]
  exact Int.mul_le_mul_of_nonneg_right (by omega) G.cost

/-- Test one more label and continue only on success. A tail charged
at most K in expectation before the test uses budget C+K in total. -/
theorem Batch.onSuccess (free : G.free x i) (tail : Batch G (G.mark x i true) t k)
    (limit : G.U i*k ≤ G.den i*G.K) : Batch G x (.ask i t .stop) (G.C i+G.K) := by
  apply Batch.weighted free tail (Batch.stop (k := 0) (Int.le_refl _))
  simp only [Model.mix, Int.mul_zero, Int.add_zero, Int.mul_add]
  omega

/-- The second-batch probe j is followed by at most M-2 more labels
on success. The old schedule may already have stopped. -/
theorem Batch.later {M : Nat} {js : List I} (free : G.free x i)
    (same : ∀ j, G.C j = G.C i) (size : js.length ≤ M-2)
    (limit : G.D i*((M-2 : Nat) : Int) ≤ G.den i)
    (tail : Batch G (G.mark x i true) t (cost G js)) :
    Batch G x (.ask i t .stop) (G.C i+G.K) := by
  apply onSuccess free tail
  rw [total same]
  exact Int.mul_le_mul_of_nonneg_right
    (Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) (G.failure i)) limit) G.cost

/-- Pay for a simultaneous extra test even on an opening mismatch. -/
theorem Batch.mismatch {M : Nat} (free : G.free x i) (large : 4 ≤ M)
    (limit : G.D i*((M-2 : Nat) : Int) ≤ G.den i) : Batch G x (.ask i .stop .stop) G.K :=
  .ask free (.stop (Int.le_refl 0)) (.stop (Int.le_refl 0))
    (by simpa using extra large limit)

/-- Compare a compulsory sequence to stopping at its root. -/
theorem Batch.loss (test : Probe G V) (bound : Bound G V)
    (ok : Batch G x t k) (ev : Mean G V x t a) : a ≤ V x ∧ V x ≤ a+k := by
  induction ok generalizing a with
  | stop h => cases ev; omega
  | @ask x i l r k m free _ _ cost left right =>
    cases ev with
    | ask u v eq =>
      obtain ⟨l1,l2⟩ := left u
      obtain ⟨r1,r2⟩ := right v
      constructor
      · exact plain (by omega) (test x i free) l1 r1
      · have h := bound i x free
        have e := Int.add_le_add
          (Int.mul_le_mul_of_nonneg_left l2 (Int.le_of_lt (G.success i)))
          (Int.mul_le_mul_of_nonneg_left r2 (G.failure i))
        have p := Int.mul_le_mul_of_nonneg_left cost (Int.le_of_lt (pos G i))
        apply Int.le_of_mul_le_mul_left _ (pos G i)
        simp only [Model.mix, Model.den, Int.add_mul, Int.mul_add] at eq h e p ⊢
        omega
  | @weighted x i l r k p q free _ _ budget left right =>
    cases ev with
    | ask u v eq =>
      obtain ⟨l1,l2⟩ := left u
      obtain ⟨r1,r2⟩ := right v
      constructor
      · exact plain (by omega) (test x i free) l1 r1
      · have h := bound i x free
        have e := Int.add_le_add
          (Int.mul_le_mul_of_nonneg_left l2 (Int.le_of_lt (G.success i)))
          (Int.mul_le_mul_of_nonneg_left r2 (G.failure i))
        apply Int.le_of_mul_le_mul_left _ (pos G i)
        simp only [Model.mix, Int.mul_add] at eq h e budget ⊢
        omega

/-- Pair the common opening tests, then allow the two tails to differ.
No allowance for the old tail enters the resulting comparison. -/
inductive Pair (G : Model S I) : S → Plan I → Plan I → Int → Prop
  | tails {x t c m k} (old : Batch G x t m) (new : Batch G x c k) : Pair G x t c k
  | ask {x i l r u v p q k} (left : Pair G (G.mark x i true) l u p)
      (right : Pair G (G.mark x i false) r v q)
      (pay : G.mix i p q ≤ G.den i*k) : Pair G x (.ask i l r) (.ask i u v) k

/-- Use this rule on other common opener tests. -/
theorem Pair.both {l r u v : Plan I} (left : Pair G (G.mark x i true) l u k)
    (right : Pair G (G.mark x i false) r v k) :
    Pair G x (.ask i l r) (.ask i u v) k :=
  .ask left right (by simp [Model.mix, Model.den, Int.add_mul])

/-- At the distinguished working opener the off branch has no charge.
The inequality is precisely the weighted odds restriction. -/
theorem Pair.opener {l r u v : Plan I} (yes : Pair G (G.mark x i true) l u k)
    (no : Pair G (G.mark x i false) r v 0)
    (odds : G.U i*k ≤ G.den i*G.K) :
    Pair G x (.ask i l r) (.ask i u v) G.K :=
  .ask yes no (by simpa [Model.mix] using odds)

/-- If the old opener is dependent after adding i, its first successful
test can be followed by another common test. This inner test pays for
up to M-1 additional labels on its success branch at cost C+K. -/
theorem Pair.inner {M : Nat} {js : List I} {l r u v : Plan I}
    (same : ∀ j, G.C j = G.C i) (size : js.length ≤ M-1)
    (limit : G.D i*((M-2 : Nat) : Int) ≤ G.den i)
    (yes : Pair G (G.mark x i true) l u (cost G js))
    (no : Pair G (G.mark x i false) r v 0) :
    Pair G x (.ask i l r) (.ask i u v) (G.C i+G.K) := by
  apply Pair.ask yes no
  have size' := Int.mul_le_mul_of_nonneg_left
    (show (js.length : Int) ≤ ((M-2 : Nat) : Int)+1 by omega) (G.failure i)
  rw [Int.mul_add, Int.mul_one] at size'
  have p := Int.mul_le_mul_of_nonneg_right
    (show G.D i*(js.length : Int) ≤ G.den i + G.D i by omega) G.cost
  have nn : 0 ≤ G.C i := by
    apply Int.le_of_mul_le_mul_left _ (G.success i)
    rw [Int.mul_zero, G.odds]
    exact Int.mul_nonneg (G.failure i) G.cost
  have := Int.mul_nonneg (G.failure i) nn
  rw [Model.mix, total same, Int.mul_zero, Int.add_zero, Int.mul_add]
  rw [Int.add_mul, ← G.odds] at p
  simp only [Model.den, Int.add_mul] at p ⊢
  omega

/-- An earlier successful test reduces a budget of C+K to K exactly.
This can be the first test of the whole tree when there are no residents. -/
theorem Pair.outer {l r u v : Plan I}
    (yes : Pair G (G.mark x i true) l u (G.C i+G.K))
    (no : Pair G (G.mark x i false) r v 0) :
    Pair G x (.ask i l r) (.ask i u v) G.K := by
  apply opener yes no
  rw [Int.mul_add, G.odds, Model.den, Int.add_mul]
  omega

/-- Integrate the two trees up to their common opener. -/
theorem Pair.payment (test : Probe G V) (bound : Bound G V) (ok : Pair G x t c k)
    (old : Mean G V x t a) (new : Mean G V x c b) : a ≤ b+k := by
  induction ok generalizing a b with
  | tails left right =>
    exact Int.le_trans (left.loss test bound old).1 (right.loss test bound new).2
  | ask _ _ pay left right =>
    cases old with
    | ask l r eq =>
      cases new with
      | ask u v e =>
        exact mix (by omega) (by omega) (left l u) (right r v) pay

/-- The menu supplies a valid replacement schedule, the saved copy
reward and an ordering of the old simultaneous tests having the same
mean. Pair checks its relationship to the replacement tree. -/
structure Extension (M : Menu G) (V : S → Int) : Prop where
  reflect : ∀ {x i j}, G.free x i → G.free (G.mark x i false) j → G.free x j ∧ i ≠ j
  replace : ∀ {x i z t a}, G.free x i → M.hold (G.mark x i false) z t →
    Mean G V G.start t a →
    ∃ w c t', M.hold (G.mark x i true) w c ∧ z+G.K ≤ w ∧
      Mean G V G.start t' a ∧ Pair G G.start t' c G.K

namespace Extension

variable (ext : Extension M V)
include ext

/-- The saved retry covers the entire possible drop in fresh mean,
including when hold transitions are discounted. -/
theorem hold (step : Step M V W) (test : Probe G V) (bound : Bound G V)
    (free : G.free x i) (ok : M.hold (G.mark x i false) z t)
    (ev : Mean G V G.start t a) (tight : M.den*W (G.mark x i false) ≤ M.den*z + M.num*a) :
    W (G.mark x i false) ≤ W (G.mark x i true) := by
  obtain ⟨w, c, t', row, saved, old, pair⟩ := ext.replace free ok ev
  obtain ⟨b, new, pay⟩ := step.hold row
  have h := Int.mul_le_mul_of_nonneg_left (pair.payment test bound old new) M.lower
  have e := Int.mul_le_mul_of_nonneg_left saved (Int.le_of_lt M.positive)
  have := Int.mul_le_mul_of_nonneg_right M.upper G.cost
  apply Int.le_of_mul_le_mul_left _ M.positive
  rw [Int.mul_add] at h e
  omega

/-- Descend in the number of unmarked labels. The first comparison
is failed against working, and it pays for the case of a tight probe
of i itself. -/
theorem signs (step : Step M V W) (test : Probe G V) (bound : Bound G V)
    (free : G.free x i) : W (G.mark x i false) ≤ W x ∧ W x ≤ W (G.mark x i true) := by
  suffices ∀ n x, G.height x < n → G.free x i →
      W (G.mark x i false) ≤ W x ∧ W x ≤ W (G.mark x i true) from
    this (G.height x + 1) x (Nat.lt_succ_self _) free
  intro n
  induction n with
  | zero => intro x hx; omega
  | succ n ih =>
    intro y hy fy
    have down := fun (j : I) (ok : G.free y j) (diff : i ≠ j) (b : Bool) =>
      ih (G.mark y j b) (by have := G.drop ok b; omega)
        (G.keep ok fy (Ne.symm diff) b)
    have order : W (G.mark y i false) ≤ W (G.mark y i true) := by
      rcases step.best (G.mark y i false) with ⟨j, hj, best⟩ | ⟨z, t, a, ok, ev, best⟩
      · obtain ⟨ok, diff⟩ := ext.reflect fy hj
        have live := step.test _ _ (G.keep fy ok diff true)
        simp only [G.swap fy ok diff] at best live
        have l := down j ok diff true
        have r := down j ok diff false
        exact plain best live (Int.le_trans l.1 l.2) (Int.le_trans r.1 r.2)
      · exact ext.hold step test bound fy ok ev best
    constructor
    · have h := step.test y i fy
      have t := Int.mul_le_mul_of_nonneg_left order (Int.le_of_lt (G.success i))
      apply Int.le_of_mul_le_mul_left _ (pos G i)
      simp only [Model.den, Model.mix, Int.add_mul] at h ⊢
      omega
    · rcases step.best y with ⟨j, ok, best⟩ | ⟨z, t, a, ok, ev, best⟩
      · by_cases diff : i = j
        · subst j
          have t := Int.mul_le_mul_of_nonneg_left order (G.failure i)
          apply Int.le_of_mul_le_mul_left _ (pos G i)
          simp only [Model.den, Model.mix, Int.add_mul] at best ⊢
          omega
        · have live := step.test _ _ (G.keep fy ok diff true)
          simp only [G.swap fy ok diff] at live
          exact plain best live (down j ok diff true).2 (down j ok diff false).2
      · exact (step.branches test (bound i) fy ok ev best).1

/-- The one-probe estimate at the preceding round is sufficient. -/
theorem finite {n : Nat} (prev : Rounds M n V) (step : Step M V W) (free : G.free x i) :
    W (G.mark x i false) ≤ W x ∧ W x ≤ W (G.mark x i true) :=
  ext.signs step prev.bounds.1 prev.bounds.2 free

/-- Every finite stationary solution satisfies both signs. -/
theorem stationary (fixed : Step M V V) (states : List S) (all : ∀ p, p ∈ states)
    (free : G.free x i) : V (G.mark x i false) ≤ V x ∧ V x ≤ V (G.mark x i true) :=
  ext.signs fixed fixed.test (fixed.stationary states all) free

/-- There is no cost to forgetting the unused working labels of a
tight hold. Equality persists for that same hold at the reduced state. -/
theorem forget (fixed : Step M V V) (states : List S) (all : ∀ p, p ∈ states)
    (steps : Marks G x y []) (available : M.hold x z t) (ev : Mean G V G.start t a)
    (tight : M.den*V y ≤ M.den*z + M.num*a) :
    V x = V y ∧ M.den*V x = M.den*z + M.num*a := by
  have up : V x ≤ V y := by
    clear tight
    generalize h : ([] : List I) = js at steps
    induction steps with
    | nil => exact Int.le_refl _
    | live _ free ih =>
      exact Int.le_trans (ih h) (ext.stationary fixed states all free).2
    | dead => cases h
  obtain ⟨b, alt, pay⟩ := fixed.hold available
  have unique : ∀ {x t a b}, Mean G V x t a → Mean G V x t b → a = b := by
    intro x t a b u v
    induction u generalizing b with
    | stop => cases v; rfl
    | @ask x j _ _ _ _ _ _ _ eq left right =>
      cases v with
      | ask l r e =>
        rw [left l, right r, ← e] at eq
        exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (pos G j)) eq
  rw [unique alt ev] at pay
  have low := Int.le_of_mul_le_mul_left (Int.le_trans tight pay) M.positive
  have eq : V x = V y := by omega
  rw [eq] at pay ⊢
  omega

end Extension
end Routing.ReturnRank
