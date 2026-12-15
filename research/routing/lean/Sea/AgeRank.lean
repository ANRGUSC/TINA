import Std

/-!
# A pair test for loss of live information

Rank is the maximum number of hits over a nonempty action menu.
This definition also works if only maximal actions are listed.
The local theorem constructs a common optimizer from two extreme
completions. The global theorem uses every background of each stale pair.
-/

namespace Routing.AgeRank
noncomputable section

abbrev Mask (ι : Type) := ι → Prop
variable {ι : Type}

def add (i : ι) (S : Mask ι) : Mask ι := fun x => x = i ∨ S x
def join (B T : Mask ι) : Mask ι := fun x => B x ∨ T x
def inside (T U : Mask ι) : Prop := ∀ i, T i → U i
def current (U B : Mask ι) : Prop := ∀ i, U i → ¬B i
def empty : Mask ι := fun _ => False

private def bit (p : Prop) : Nat := by classical exact if p then 1 else 0

@[simp] private theorem bit_true : bit True = 1 := by simp [bit]
@[simp] private theorem bit_false : bit False = 0 := by simp [bit]

private theorem bit_le (p : Prop) : bit p ≤ 1 := by
  unfold bit
  split <;> omega

def count (S : Mask ι) : List ι → Nat
  | [] => 0
  | i :: xs => bit (S i) + count S xs

private theorem count_bound (S : Mask ι) (xs : List ι) : count S xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    have := bit_le (S i)
    rw [count, List.length_cons]
    omega

private theorem count_step (A S : Mask ι) (i : ι) (hi : ¬S i)
    (xs : List ι) (nd : xs.Nodup) :
    count (fun x => A x ∧ add i S x) xs =
      count (fun x => A x ∧ S x) xs + bit (A i ∧ i ∈ xs) := by
  induction xs with
  | nil => simp [count]
  | cons j xs ih =>
    obtain ⟨miss, tail⟩ := List.nodup_cons.mp nd
    rw [count, count, ih tail]
    by_cases hj : j = i
    · subst j
      simp [add, hi, miss, Nat.add_comm]
    · simp [add, hj, Ne.symm hj, Nat.add_assoc]

/-- A bounded nonempty set of natural scores has an attaining action. -/
private theorem best {α : Type} (ok : α → Prop) (score : α → Nat)
    (exists_ok : ∃ a, ok a) (n : Nat) (bound : ∀ a, ok a → score a ≤ n) :
    ∃ a, ok a ∧ ∀ b, ok b → score b ≤ score a := by
  induction n with
  | zero =>
    obtain ⟨a, ha⟩ := exists_ok
    exact ⟨a, ha, fun b hb => Nat.le_trans (bound b hb) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases top : ∃ a, ok a ∧ score a = n + 1
    · obtain ⟨a, ha, hit⟩ := top
      exact ⟨a, ha, fun b hb => hit.symm ▸ bound b hb⟩
    apply ih
    intro b hb
    have ne : score b ≠ n + 1 := fun h => top ⟨b, hb, h⟩
    have := bound b hb
    omega

structure Menu (ι : Type) where
  labels : List ι
  nodup : labels.Nodup
  covers : ∀ i, i ∈ labels
  ok : Mask ι → Prop
  nonempty : ∃ A, ok A

variable (m : Menu ι)

def score (A S : Mask ι) := count (fun i => A i ∧ S i) m.labels

private theorem winner (S : Mask ι) :
    ∃ A, m.ok A ∧ ∀ F, m.ok F → score m F S ≤ score m A S :=
  best m.ok (fun A => score m A S) m.nonempty m.labels.length
    (fun _ _ => count_bound _ _)

def rank (S : Mask ι) := score m (Classical.choose (winner m S)) S

theorem attains (S : Mask ι) : ∃ A, m.ok A ∧ score m A S = rank m S :=
  ⟨_, (Classical.choose_spec (winner m S)).1, rfl⟩

theorem upper {A : Mask ι} (ha : m.ok A) (S : Mask ι) : score m A S ≤ rank m S :=
  (Classical.choose_spec (winner m S)).2 A ha

private theorem score_step (A S : Mask ι) (i : ι) (hi : ¬S i) :
    score m A (add i S) = score m A S + bit (A i) := by
  simpa [score, m.covers] using count_step A S i hi m.labels m.nodup

theorem unitStep (S : Mask ι) (i : ι) (hi : ¬S i) :
    rank m S ≤ rank m (add i S) ∧ rank m (add i S) ≤ rank m S + 1 := by
  obtain ⟨A, ha, ea⟩ := attains m S
  obtain ⟨F, hf, ef⟩ := attains m (add i S)
  have lo := upper m ha (add i S)
  have up := upper m hf S
  rw [score_step m A S i hi] at lo
  rw [score_step m F S i hi] at ef
  have := bit_le (F i)
  omega

private theorem maskInduction (m : Menu ι) (Q : Mask ι → Prop) (base : Q empty)
    (step : ∀ T i, ¬T i → Q T → Q (add i T)) (T : Mask ι) : Q T := by
  have aux : ∀ (xs : List ι) (S : Mask ι), (∀ i, S i → i ∈ xs) → Q S := by
    intro xs
    induction xs with
    | nil =>
      intro S sub
      have e : S = empty :=
        funext fun i => propext ⟨fun h => List.not_mem_nil (sub i h), False.elim⟩
      exact e.symm ▸ base
    | cons i xs ih =>
      intro S sub
      by_cases hi : S i
      · let F : Mask ι := fun j => S j ∧ j ≠ i
        have hf : Q F := ih F fun j hj => (List.mem_cons.mp (sub j hj.1)).resolve_left hj.2
        have e : add i F = S := by
          funext j
          by_cases hj : j = i <;> simp [add, F, hj, hi]
        exact e ▸ step F i (fun h => h.2 rfl) hf
      · exact ih S fun j hj =>
          (List.mem_cons.mp (sub j hj)).resolve_left fun e => hi (e ▸ hj)
  exact aux m.labels T fun i _ => m.covers i

private theorem join_add (B T : Mask ι) (i : ι) :
    join B (add i T) = add i (join B T) := by
  funext x
  exact propext (or_left_comm : B x ∨ x = i ∨ T x ↔ x = i ∨ B x ∨ T x)

@[simp] private theorem join_empty (B : Mask ι) : join B empty = B := by
  funext x
  simp [join, empty]

/-- A common optimizer for the current live labels B and all stale completions. -/
def Common (U B : Mask ι) : Prop :=
  ∃ A, m.ok A ∧ ∀ T, inside T U → score m A (join B T) = rank m (join B T)

/-- Distinct stale labels never interact, even with any other labels live.
Cross-addition keeps both signs of the mixed difference visible in Nat. -/
def NoPair (U : Mask ι) : Prop :=
  ∀ i j, U i → U j → i ≠ j → ∀ S, ¬S i → ¬S j →
    rank m (add i (add j S)) + rank m S = rank m (add i S) + rank m (add j S)

def Free (U : Mask ι) : Prop := ∀ B, current U B → Common m U B

def positive (U B : Mask ι) : Mask ι :=
  fun i => U i ∧ rank m B < rank m (add i B)

def rest (U B : Mask ι) : Mask ι := fun i => U i ∧ ¬positive m U B i

def Extremes (U B : Mask ι) : Prop :=
  rank m (join B (positive m U B)) = rank m B + count (positive m U B) m.labels ∧
  rank m (join B (rest m U B)) = rank m B

def Modular (U B : Mask ι) : Prop :=
  ∀ T, inside T U → rank m (join B T) = rank m B + score m (positive m U B) T

variable {U B : Mask ι}

/-- Adding other stale labels preserves the marginal of i. -/
private theorem constantStep (flat : NoPair m U) (hb : current U B)
    {i : ι} (hi : U i) (T : Mask ι) :
    inside T U → ¬T i →
    rank m (add i (join B T)) + rank m B =
      rank m (join B T) + rank m (add i B) := by
  induction T using maskInduction m with
  | base => simp [Nat.add_comm]
  | step T j fresh ih =>
    intro sub ni
    have uj := sub j (Or.inl rfl)
    have noti : ¬join B T i :=
      fun h => (h.elim (hb i hi) (fun hti => ni (Or.inr hti)))
    have notj : ¬join B T j := fun h => h.elim (hb j uj) fresh
    have rect := flat i j hi uj (fun e => ni (Or.inl e)) (join B T) noti notj
    have prev := ih (fun k hk => sub k (Or.inr hk)) (fun h => ni (Or.inr h))
    rw [join_add]
    omega

private theorem count_empty (xs : List ι) : count empty xs = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [count, ih, empty, bit_false, Nat.zero_add]

@[simp] private theorem score_empty (A : Mask ι) : score m A empty = 0 := by
  simp [score, empty]
  exact count_empty m.labels

theorem modular_of_noPair (flat : NoPair m U) (hb : current U B) : Modular m U B := by
  intro T
  induction T using maskInduction m with
  | base => simp
  | step T i fresh ih =>
    intro sub
    have ui := sub i (Or.inl rfl)
    have prev := ih (fun k hk => sub k (Or.inr hk))
    have slope := constantStep m flat hb ui T (fun k hk => sub k (Or.inr hk)) fresh
    have bounds := unitStep m B i (hb i ui)
    rw [join_add, score_step m _ T i fresh]
    by_cases pos : rank m B < rank m (add i B) <;>
      simp [positive, ui, pos] <;> omega

theorem modular_of_common (h : Common m U B) (hb : current U B) : Modular m U B := by
  obtain ⟨A, _, wins⟩ := h
  have base : score m A B = rank m B := by
    simpa using wins empty (fun _ h => False.elim h)
  have single (i : ι) (hi : U i) : positive m U B i ↔ A i := by
    have atOne := wins (add i empty) (by
      rintro j (rfl | h)
      · exact hi
      · exact False.elim h)
    rw [join_add, join_empty, score_step m A B i (hb i hi), base] at atOne
    by_cases hit : A i <;> simp [positive, hi, hit, ← atOne]
  intro T
  induction T using maskInduction m with
  | base => simp
  | step T i fresh ih =>
    intro sub
    have ui := sub i (Or.inl rfl)
    have small : inside T U := fun k hk => sub k (Or.inr hk)
    have miss : ¬join B T i := fun h => h.elim (hb i ui) fresh
    rw [← wins _ sub, join_add, score_step m _ _ _ miss, wins _ small, ih small,
        score_step m _ _ _ fresh, single i ui, Nat.add_assoc]

theorem extremes_of_modular (h : Modular m U B) : Extremes m U B := by
  constructor
  · rw [h _ (fun _ hi => hi.1)]
    simp [score]
  · rw [h _ (fun _ hi => hi.1)]
    have dis : (fun i => positive m U B i ∧ rest m U B i) = empty := by
      funext i
      exact propext ⟨fun x => x.2.2 x.1, False.elim⟩
    rw [score, dis, count_empty, Nat.add_zero]

/-- Pointwise accounting comparing A at the positive extreme and F
at an arbitrary completion T. Hits transferred to T or to the complementary
extreme are free. At most one residual hit is charged to each positive label. -/
private theorem charge (a f b t p u : Prop) (sub : t → u) :
    bit (a ∧ (b ∨ p)) + bit (f ∧ (b ∨ t)) ≤
    bit (a ∧ (b ∨ t)) + bit (f ∧ (b ∨ u ∧ ¬p)) + bit p := by
  have hf := bit_le f
  have ha := bit_le a
  by_cases ht : t
  · by_cases hp : p <;> by_cases hb : b <;> simp [hp, hb, ht, sub ht] <;> omega
  · by_cases hp : p <;> by_cases hb : b <;> simp [hp, hb, ht] <;> omega

private theorem compareScores (A F : Mask ι) {T : Mask ι} (sub : inside T U) :
    score m A (join B (positive m U B)) + score m F (join B T) ≤
    score m A (join B T) + score m F (join B (rest m U B)) +
      count (positive m U B) m.labels := by
  unfold score
  generalize m.labels = xs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    have step := charge (A i) (F i) (B i) (T i) (positive m U B i) (U i) (sub i)
    simp only [count, join, rest] at ih ⊢
    omega

/-- Every optimizer at the positive extreme works for all completions. -/
theorem extend_optimum (he : Extremes m U B) {A : Mask ι} (ha : m.ok A)
    (opt : score m A (join B (positive m U B)) = rank m (join B (positive m U B)))
    {T : Mask ι} (sub : inside T U) : score m A (join B T) = rank m (join B T) := by
  obtain ⟨F, hf, ef⟩ := attains m (join B T)
  have compare := compareScores m (B := B) A F sub
  have high := upper m ha (join B T)
  have low := upper m hf (join B (rest m U B))
  rw [opt, he.1, ef] at compare
  rw [he.2] at low
  omega

theorem common_iff_extremes (hb : current U B) : Common m U B ↔ Extremes m U B := by
  constructor
  · exact fun h => extremes_of_modular m (modular_of_common m h hb)
  intro he
  obtain ⟨A, ha, opt⟩ := attains m (join B (positive m U B))
  exact ⟨A, ha, fun _ sub => extend_optimum m he ha opt sub⟩

theorem common_iff_modular (hb : current U B) : Common m U B ↔ Modular m U B :=
  ⟨fun h => modular_of_common m h hb,
   fun h => (common_iff_extremes m hb).mpr (extremes_of_modular m h)⟩

def observe (U S : Mask ι) : Mask ι := fun i => S i ∧ ¬U i

private theorem visible (U S : Mask ι) : current U (observe U S) :=
  fun _ hi h => h.2 hi

private theorem observe_add {i : ι} (ui : U i) (S : Mask ι) :
    observe U (add i S) = observe U S := by
  funext j
  by_cases e : j = i <;> simp [observe, add, e, ui]

private theorem observe_join (hb : current U B) {T : Mask ι} (sub : inside T U) :
    observe U (join B T) = B := by
  funext i
  exact propext ⟨fun h => h.1.resolve_right fun ht => h.2 (sub i ht),
    fun hi => ⟨Or.inl hi, fun ui => hb i ui hi⟩⟩

private theorem recover {A : Mask ι}
    (wins : ∀ T, inside T U → score m A (join B T) = rank m (join B T))
    (S : Mask ι) (seen : observe U S = B) : score m A S = rank m S := by
  let T : Mask ι := fun j => S j ∧ U j
  have e : join B T = S := by
    rw [← seen]
    funext j
    by_cases uj : U j <;> simp [join, observe, T, uj]
  simpa only [e] using wins T (fun _ h => h.2)

/-- All four corners have the same observation. Comparing the two
marginals of i cancels the fixed action's contribution. -/
theorem noPair_of_free (h : Free m U) : NoPair m U := by
  intro i j ui uj ne S ni _
  obtain ⟨A, _, wins⟩ := h _ (visible U S)
  have fresh : ¬add j S i := fun hij => hij.elim ne ni
  rw [← recover m wins _ ((observe_add ui _).trans (observe_add uj _)),
      ← recover m wins S rfl, ← recover m wins _ (observe_add ui S),
      ← recover m wins _ (observe_add uj S),
      score_step m A _ i fresh, score_step m A S i ni]
  omega

theorem free_iff_noPair (U : Mask ι) : Free m U ↔ NoPair m U := by
  constructor
  · exact noPair_of_free m
  exact fun h _ hb => (common_iff_modular m hb).mpr (modular_of_noPair m h hb)

theorem free_iff_extremes (U : Mask ι) :
    Free m U ↔ ∀ B, current U B → Extremes m U B :=
  ⟨fun h B hb => (common_iff_extremes m hb).mp (h B hb),
   fun h B hb => (common_iff_extremes m hb).mpr (h B hb)⟩

/-- Positive integer masses after clearing denominators. Repeated rows
are harmless. No product or symmetry assumption is made. -/
structure Law (ι : Type) where
  states : List (Mask ι)
  covers : ∀ S, S ∈ states
  weight : Mask ι → Nat
  pos : ∀ S, 0 < weight S

def total (law : Law ι) (f : Mask ι → Nat) : Nat :=
  (law.states.map (fun S => law.weight S * f S)).sum

private theorem total_compare (law : Law ι) {f g : Mask ι → Nat} (h : ∀ S, f S ≤ g S) :
    total law f ≤ total law g ∧ (total law f = total law g → ∀ S, f S = g S) := by
  let v := fun S => law.weight S * f S
  let w := fun S => law.weight S * g S
  have aux (xs : List (Mask ι)) :
      (xs.map v).sum ≤ (xs.map w).sum ∧
      ((xs.map v).sum = (xs.map w).sum → ∀ S, S ∈ xs → f S = g S) := by
    induction xs with
    | nil => simp
    | cons S xs ih =>
      have le : v S ≤ w S := Nat.mul_le_mul_left _ (h S)
      have tail := ih.1
      simp only [List.map_cons, List.sum_cons]
      refine ⟨Nat.add_le_add le tail, ?_⟩
      intro e T ht
      rcases List.mem_cons.mp ht with rfl | mem
      · exact Nat.eq_of_mul_eq_mul_left (law.pos _) (show v T = w T by omega)
      · exact ih.2 (by omega) T mem
  exact ⟨(aux law.states).1, fun e S => (aux law.states).2 e S (law.covers S)⟩

abbrev Policy (ι : Type) := Mask ι → Mask ι

def legal (π : Policy ι) : Prop := ∀ B, m.ok (π B)

def payoff (U : Mask ι) (π : Policy ι) (S : Mask ι) : Nat :=
  score m (π (observe U S)) S

def live (law : Law ι) : Nat := total law (rank m)

private theorem bestPolicy (law : Law ι) (U : Mask ι) :
    ∃ π, legal m π ∧ ∀ σ, legal m σ →
      total law (payoff m U σ) ≤ total law (payoff m U π) := by
  obtain ⟨A, ha⟩ := m.nonempty
  exact best (legal m) (fun π => total law (payoff m U π)) ⟨fun _ => A, fun _ => ha⟩
    (live m law) fun π hp =>
      (total_compare law (f := payoff m U π) (g := rank m)
        (fun S => upper m (hp _) S)).1

/-- Maximum over all legal rules based only on the current live subset. -/
def held (law : Law ι) (U : Mask ι) : Nat :=
  total law (payoff m U (Classical.choose (bestPolicy m law U)))

theorem held_le_live (law : Law ι) (U : Mask ι) : held m law U ≤ live m law :=
  (total_compare law (f := payoff m U (Classical.choose (bestPolicy m law U)))
    (g := rank m) (fun S => upper m ((Classical.choose_spec (bestPolicy m law U)).1 _) S)).1

theorem zeroLoss_iff_free (law : Law ι) (U : Mask ι) : held m law U = live m law ↔ Free m U := by
  let π := Classical.choose (bestPolicy m law U)
  have hp : legal m π := (Classical.choose_spec (bestPolicy m law U)).1
  constructor
  · intro eq B hb
    have wins := (total_compare law (f := payoff m U π) (g := rank m)
      (fun S => upper m (hp _) S)).2 eq
    refine ⟨π B, hp B, fun T sub => ?_⟩
    simpa only [payoff, observe_join hb sub] using wins (join B T)
  intro free
  have all (B : Mask ι) : ∃ A, m.ok A ∧ (current U B →
      ∀ T, inside T U → score m A (join B T) = rank m (join B T)) := by
    by_cases hb : current U B
    · obtain ⟨A, ha, wins⟩ := free B hb
      exact ⟨A, ha, fun _ => wins⟩
    · obtain ⟨A, ha⟩ := m.nonempty
      exact ⟨A, ha, fun h => False.elim (hb h)⟩
  let σ : Policy ι := fun B => Classical.choose (all B)
  have hs : legal m σ := fun B => (Classical.choose_spec (all B)).1
  have full : payoff m U σ = rank m := by
    funext S
    exact recover m ((Classical.choose_spec (all _)).2 (visible U S)) S rfl
  have lower := (Classical.choose_spec (bestPolicy m law U)).2 σ hs
  rw [full] at lower
  exact Nat.le_antisymm (held_le_live m law U) lower

/-- Full-support live information has zero value precisely when the
stale labels contain no pair with a nonzero mixed difference. -/
theorem zeroLoss_iff_noPair (law : Law ι) (U : Mask ι) :
    held m law U = live m law ↔ NoPair m U :=
  (zeroLoss_iff_free m law U).trans (free_iff_noPair m U)

theorem zeroLoss_iff_extremes (law : Law ι) (U : Mask ι) :
    held m law U = live m law ↔ ∀ B, current U B → Extremes m U B :=
  (zeroLoss_iff_free m law U).trans (free_iff_extremes m U)

/-- A strict improvement is witnessed by four concrete live sets. -/
theorem strictLoss_iff_witness (law : Law ι) (U : Mask ι) :
    held m law U < live m law ↔
    ∃ i j, U i ∧ U j ∧ i ≠ j ∧ ∃ S, ¬S i ∧ ¬S j ∧
      rank m (add i (add j S)) + rank m S ≠ rank m (add i S) + rank m (add j S) := by
  rw [Nat.lt_iff_le_and_ne, and_iff_right (held_le_live m law U), Ne,
      zeroLoss_iff_noPair, NoPair]
  simp only [Classical.not_forall, exists_prop, Ne]

/-- Heredity identifies hit rank with the size of a largest feasible
subset of S. All previous results allow even a menu of facets alone. -/
theorem subset_rank
    (shrink : ∀ A F, m.ok A → inside F A → m.ok F) (S : Mask ι) :
    ∃ A, m.ok A ∧ inside A S ∧ count A m.labels = rank m S ∧
      ∀ F, m.ok F → inside F S → count F m.labels ≤ count A m.labels := by
  obtain ⟨A, ha, ea⟩ := attains m S
  let D : Mask ι := fun i => A i ∧ S i
  refine ⟨D, shrink A D ha (fun _ h => h.1), (fun _ h => h.2), ea, ?_⟩
  intro F hf sub
  have eq : (fun i => F i ∧ S i) = F :=
    funext fun i => propext ⟨And.left, fun h => ⟨h, sub i h⟩⟩
  have le := upper m hf S
  rw [score, eq, ← ea] at le
  exact le

end
end Routing.AgeRank
