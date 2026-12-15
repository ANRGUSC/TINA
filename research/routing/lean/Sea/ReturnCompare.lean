import Sea.ReturnProbe

/-!
# Comparing marks when the opening batch ends the fresh transition

Delete a failed retry, ignore a working label, or replace all sends on
one working label by idles and add a retry. For the last operation the
fresh tree either stays unchanged or gains a test. Distinct labels may
have different success probabilities.
-/

namespace Routing.ReturnCompare

open Routing.MultiDrift (Plan)
open Routing.ReturnProbe

variable {S I : Type} {G : Model S I} {M : Menu G} {V : S → Int}
variable {x y : S} {i : I} {t c : Plan I} {a b z : Int}

private theorem positive (G : Model S I) (i : I) : 0 < G.den i := by
  unfold Model.den
  have := G.success i
  have := G.failure i
  omega

private theorem paid (G : Model S I) (i : I) : 0 ≤ G.C i := by
  apply Int.le_of_mul_le_mul_left _ (G.success i)
  rw [Int.mul_zero, G.odds]
  exact Int.mul_nonneg (G.failure i) G.cost

private theorem leq {u v : Int} (h : u = v) : u ≤ v := by omega

private theorem constant {j : I} {x y l r u v k : Int}
    (best : G.den j*x ≤ G.mix j l r) (other : G.mix j u v ≤ G.den j*y)
    (left : l ≤ u+k) (right : r ≤ v+k) : x ≤ y+k := by
  apply Int.le_of_mul_le_mul_left _ (positive G j)
  have h := Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left left (Int.le_of_lt (G.success j)))
    (Int.mul_le_mul_of_nonneg_left right (G.failure j))
  simp only [Model.mix, Model.den, Int.mul_add, Int.add_mul] at best other h ⊢
  omega

private theorem sameMean (h : Mean G V x t a) (g : Mean G V x t b) : a = b := by
  induction h generalizing b with
  | stop => cases g; rfl
  | @ask x j _ _ _ _ _ _ _ eq left right =>
    cases g with
    | ask l r e =>
      rw [left l, right r, ← e] at eq
      exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (positive G j)) eq

private theorem reverseMean (h : Mean G V x t a) :
    Mean G (fun p => -V p) x t (-a) ∧ Cover G (fun p => -V p) x t (-a) := by
  induction h with
  | stop => exact ⟨.stop, .stop⟩
  | ask _ _ eq left right =>
    unfold Model.mix at eq
    constructor
    · exact .ask left.1 right.1 (by simp only [Model.mix, Int.mul_neg]; omega)
    · exact .ask left.2 right.2 (by simp only [Model.mix, Int.mul_neg]; omega)

private theorem reverseCap (test : Probe G V) (i : I) : Cap G (fun p => -V p) i 0 := by
  intro x free
  have e := test x i free
  simp only [Model.mix, Int.mul_neg] at e ⊢
  omega

private theorem uncut (t : Plan I) : Cut t t := by
  induction t with
  | stop => exact .stop
  | ask _ _ _ l r => exact .ask l r

/-- Delete at most one occurrence of i along each branch. At its
position the remaining tests are identical on the two outcomes. -/
inductive Omit (G : Model S I) (i : I) : S → Plan I → Plan I → Prop
  | same {x t} : Omit G i x t t
  | first {x t} (free : G.free x i) (apart : Apart G i x t) :
      Omit G i x (.ask i t t) t
  | ask {x j l r u v} (live : Omit G i (G.mark x j true) l u)
      (dead : Omit G i (G.mark x j false) r v) : Omit G i x (.ask j l r) (.ask j u v)

/-- The mean can rise by at most the odds allowance after the deletion. -/
theorem Omit.bounds (test : Probe G V) (bound : Bound G V) (cut : Omit G i x t c)
    (before : Mean G V x t a) (after : Mean G V x c b) : a ≤ b ∧ b ≤ a + G.C i := by
  induction cut generalizing a b with
  | same =>
    have := sameMean before after
    have := paid G i
    omega
  | first free apart =>
    have up := force test (bound i) apart free after (uncut _) before
    rw [Int.mul_ediv_cancel_left _ (Int.ne_of_gt (positive G i))] at up
    refine ⟨?_, up⟩
    cases before with
    | ask l r eq =>
      have h := transport (reverseCap test i) apart free (reverseMean after).1
        (reverseMean l).2 (reverseMean r).2
      apply Int.le_of_mul_le_mul_left _ (positive G i)
      simp only [Model.mix, Int.mul_neg] at eq h
      omega
  | ask _ _ left right =>
    cases before with
    | ask bl br be =>
      cases after with
      | ask al ar ae =>
        obtain ⟨lu, ld⟩ := left bl al
        obtain ⟨ru, rd⟩ := right br ar
        constructor
        · simpa only [Int.add_zero] using
            constant (k := 0) (leq be) (leq ae.symm) (by omega) (by omega)
        · exact constant (leq ae) (leq be.symm) ld rd

/-- At an announcement the compulsory fresh tree consists of the
opening batch. A is the largest reward for sending on i in every slot. -/
structure Flagged (M : Menu G) where
  A : Int
  reflect : ∀ {x i j b}, G.free x i → G.free (G.mark x i b) j → G.free x j ∧ i ≠ j
  remove : ∀ {x i z t}, G.free x i → M.hold (G.mark x i false) z t →
    ∃ c, M.hold x (z+G.K) c ∧ Omit G i G.start t c
  replace : ∀ {x i z t}, G.free x i → M.hold (G.mark x i true) z t →
    ∃ w c, M.hold (G.mark x i false) w c ∧ z ≤ w+A+G.K ∧ Omit G i G.start c t

namespace Flagged

variable (F : Flagged M)

def price (i : I) := F.A + G.K + G.C i

variable {W : S → Int}

include F in
private theorem minusHold (step : Step M V W) (test : Probe G V)
    (bound : Bound G V) (free : G.free x i)
    (ok : M.hold (G.mark x i false) z t) (ev : Mean G V G.start t a)
    (best : M.den*W (G.mark x i false) ≤ M.den*z + M.num*a) :
    W (G.mark x i false) ≤ W x := by
  obtain ⟨c, row, cut⟩ := F.remove free ok
  obtain ⟨w, next, pay⟩ := step.hold row
  have h := Int.mul_le_mul_of_nonneg_left (cut.bounds test bound ev next).1 M.lower
  have := Int.mul_nonneg (Int.le_of_lt M.positive) G.cost
  apply Int.le_of_mul_le_mul_left _ M.positive
  rw [Int.mul_add] at pay
  omega

private theorem plusHold (step : Step M V W) (test : Probe G V)
    (bound : Bound G V) (free : G.free x i)
    (ok : M.hold (G.mark x i true) z t) (ev : Mean G V G.start t a)
    (best : M.den*W (G.mark x i true) ≤ M.den*z + M.num*a) :
    W (G.mark x i true) ≤ W (G.mark x i false) + F.price i := by
  obtain ⟨w, c, row, change, cut⟩ := F.replace free ok
  obtain ⟨b, more, pay⟩ := step.hold row
  have h := Int.mul_le_mul_of_nonneg_left (cut.bounds test bound more ev).2 M.lower
  have r := Int.mul_le_mul_of_nonneg_left change (Int.le_of_lt M.positive)
  have := Int.mul_le_mul_of_nonneg_right M.upper (paid G i)
  apply Int.le_of_mul_le_mul_left _ M.positive
  simp only [price, Int.mul_add] at r h ⊢
  omega

private theorem middle (_free : G.free x i) (low : W (G.mark x i false) ≤ W x)
    (best : G.den i*W x ≤ G.mix i (W (G.mark x i true)) (W (G.mark x i false))) :
    W x ≤ W (G.mark x i true) := by
  have := Int.mul_le_mul_of_nonneg_left low (G.failure i)
  apply Int.le_of_mul_le_mul_left _ (G.success i)
  simp only [Model.den, Model.mix, Int.add_mul] at best
  omega

/-- Couple the three optimal decisions. Each further probe of j uses
the same comparison at both children, with one fewer free label. -/
theorem update (step : Step M V W) (test : Probe G V)
    (bound : Bound G V) (free : G.free x i) :
    W (G.mark x i false) ≤ W x ∧ W x ≤ W (G.mark x i true) ∧
    W (G.mark x i true) ≤ W (G.mark x i false) + F.price i := by
  suffices ∀ n x, G.height x < n → G.free x i →
      W (G.mark x i false) ≤ W x ∧ W x ≤ W (G.mark x i true) ∧
      W (G.mark x i true) ≤ W (G.mark x i false) + F.price i from
    this (G.height x + 1) x (Nat.lt_succ_self _) free
  intro n
  induction n with
  | zero => intro x hx; omega
  | succ n ih =>
    intro y hy fy
    have down := fun (j : I) (ok : G.free y j) (diff : i ≠ j) (b : Bool) =>
      ih (G.mark y j b) (by have := G.drop ok b; omega)
        (G.keep ok fy (Ne.symm diff) b)
    have low : W (G.mark y i false) ≤ W y := by
      rcases step.best (G.mark y i false) with ⟨j, hj, best⟩ | ⟨z, t, a, ok, ev, best⟩
      · obtain ⟨ok, diff⟩ := F.reflect fy hj
        simp only [G.swap fy ok diff] at best
        have l := (down j ok diff true).1
        have r := (down j ok diff false).1
        simpa only [Int.add_zero] using
          constant (k := 0) best (step.test _ _ ok) (by omega) (by omega)
      · exact F.minusHold step test bound fy ok ev best
    refine ⟨low, ?_, ?_⟩
    · rcases step.best y with ⟨j, ok, best⟩ | ⟨z, t, a, ok, ev, best⟩
      · by_cases diff : i = j
        · subst j
          exact middle fy low best
        · have live := step.test _ _ (G.keep fy ok diff true)
          simp only [G.swap fy ok diff] at live
          have l := (down j ok diff true).2.1
          have r := (down j ok diff false).2.1
          simpa only [Int.add_zero] using constant (k := 0) best live (by omega) (by omega)
      · exact (step.branches test (bound i) fy ok ev best).1
    · rcases step.best (G.mark y i true) with ⟨j, hj, best⟩ | ⟨z, t, a, ok, ev, best⟩
      · obtain ⟨ok, diff⟩ := F.reflect fy hj
        have dead := step.test _ _ (G.keep fy ok diff false)
        simp only [G.swap fy ok diff] at best dead
        exact constant best dead (down j ok diff true).2.2 (down j ok diff false).2.2
      · exact F.plusHold step test bound fy ok ev best

/-- The comparison also holds at every positive finite horizon. -/
theorem finite {n : Nat} (run : Rounds M (n+1) V) (free : G.free x i) :
    V (G.mark x i false) ≤ V x ∧ V x ≤ V (G.mark x i true) ∧
    V (G.mark x i true) ≤ V (G.mark x i false) + F.price i := by
  cases run with
  | next prev step => exact F.update step prev.bounds.1 prev.bounds.2 free

/-- The stationary comparison given a one-probe bound. -/
theorem compare (fixed : Step M V V) (bound : Bound G V) (free : G.free x i) :
    V (G.mark x i false) ≤ V x ∧ V x ≤ V (G.mark x i true) ∧
    V (G.mark x i true) ≤ V (G.mark x i false) + F.price i :=
  F.update fixed fixed.test bound free

include F in
/-- The single-mark comparison for a finite stationary Bellman solution,
with the gain subtracted from each hold reward. -/
theorem stationary (fixed : Step M V V) (states : List S) (all : ∀ p, p ∈ states)
    (free : G.free x i) :
    V (G.mark x i false) ≤ V x ∧ V x ≤ V (G.mark x i true) ∧
    V (G.mark x i true) - V (G.mark x i false) ≤ F.A + G.K + G.C i := by
  obtain ⟨lo, hi, h⟩ := F.compare fixed (fixed.stationary states all) free
  unfold price at h
  exact ⟨lo, hi, by omega⟩

end Flagged

/-- A sequence of additional marks indexed by the failed labels alone.
An empty list is exactly a sequence adding only working marks. -/
inductive Marks (G : Model S I) : S → S → List I → Prop
  | nil {x} : Marks G x x []
  | live {x y i js} (prev : Marks G x y js) (free : G.free y i) :
      Marks G x (G.mark y i true) js
  | dead {x y i js} (prev : Marks G x y js) (free : G.free y i) :
      Marks G x (G.mark y i false) (i :: js)

namespace Flagged

variable (F : Flagged M) {js : List I}

/-- The sum of individual bounds for newly failed labels. -/
def debt : List I → Int
  | [] => 0
  | j :: rest => F.price j + debt rest

/-- Working marks are free in this comparison. Each newly failed label
is charged once, at its own odds. -/
theorem path (fixed : Step M V V) (bound : Bound G V) (steps : Marks G x y js) :
    V x ≤ V y + F.debt js := by
  induction steps with
  | nil => simp [debt]
  | live _ free ih =>
    have := (F.compare fixed bound free).2.1
    omega
  | dead _ free ih =>
    obtain ⟨_, hi, gap⟩ := F.compare fixed bound free
    rw [debt]
    omega

/-- For common probabilities the bias can lose at most A+K+C per
failed mark relative to the normalized empty state. -/
theorem lower (fixed : Step M V V) (bound : Bound G V) (origin : V G.start = 0)
    (steps : Marks G G.start y js) {p : Int} (common : ∀ j, F.price j = p) :
    -(js.length : Int)*p ≤ V y := by
  have eq : ∀ l, F.debt l = (l.length : Int)*p := by
    intro l
    induction l with
    | nil => simp [debt]
    | cons j l ih =>
      rw [debt, common, ih, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
  have h := F.path fixed bound steps
  rw [origin, eq] at h
  rw [Int.neg_mul]
  omega

include F in
/-- If the same hold is available with fewer working marks, its
tightness transfers and its value is unchanged. -/
theorem forget (fixed : Step M V V) (bound : Bound G V) (steps : Marks G x y [])
    (available : M.hold x z t) (ev : Mean G V G.start t a)
    (tight : M.den*V y ≤ M.den*z + M.num*a) :
    V x = V y ∧ M.den*V x = M.den*z + M.num*a := by
  have h := F.path fixed bound steps
  rw [debt, Int.add_zero] at h
  obtain ⟨b, alt, pay⟩ := fixed.hold available
  rw [sameMean alt ev] at pay
  have low := Int.le_of_mul_le_mul_left (Int.le_trans tight pay) M.positive
  have eq : V x = V y := by omega
  rw [eq] at pay ⊢
  omega

end Flagged
end Routing.ReturnCompare
