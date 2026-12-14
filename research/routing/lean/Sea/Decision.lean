import Std

/-!
# The exact value of a routing observation

The worlds can be complete traces. One action is committed on the basis of a
single transcript. It can itself be a path, a batch plan or a contingent rule.
Any feedback available *inside* a rule must be encoded in its action space and
cost. Finite rational laws and costs can be scaled to natural numbers.

There is no bound on the algorithm's memory or computational power. The action
type need only be inhabited, since natural-valued objectives attain minima.
For finite actions there is also an executable search. A random seed selects a
whole rule independently of the world.
-/

namespace Routing.Decision

variable {W O Y A S : Type}

/-- A finite measure. Repeated entries contribute repeatedly. -/
structure Law (W : Type) where
  worlds : List W
  weight : W → Nat

def Law.live (P : Law W) (w : W) : Prop :=
  w ∈ P.worlds ∧ 0 < P.weight w

def Law.total (P : Law W) (f : W → Nat) : Nat :=
  (P.worlds.map fun w => P.weight w * f w).sum

def Law.mass (P : Law W) : Nat := P.total (fun _ => 1)

private theorem sum_add (xs : List W) (f g : W → Nat) :
    (xs.map (fun w => f w + g w)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem Law.total_add (P : Law W) (f g : W → Nat) :
    P.total (fun w => f w + g w) = P.total f + P.total g := by
  simp only [total, Nat.mul_add]
  exact sum_add P.worlds (fun w => P.weight w * f w) (fun w => P.weight w * g w)

theorem Law.total_zero_iff (P : Law W) (f : W → Nat) :
    P.total f = 0 ↔ ∀ w, P.live w → f w = 0 := by
  obtain ⟨xs, m⟩ := P
  simp only [total, live]
  induction xs with
  | nil => simp
  | cons w xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff, Nat.mul_eq_zero, ih, List.mem_cons]
    constructor
    · rintro ⟨h, hs⟩ x ⟨rfl | hx, hp⟩
      · exact h.resolve_left (Nat.ne_of_gt hp)
      · exact hs x ⟨hx, hp⟩
    · intro h
      refine ⟨?_, fun x hx => h x ⟨Or.inr hx.1, hx.2⟩⟩
      exact (Nat.eq_zero_or_pos (m w)).imp_right (fun hp => h w ⟨Or.inl rfl, hp⟩)

theorem Law.total_congr (P : Law W) {f g : W → Nat}
    (h : ∀ w, P.live w → f w = g w) : P.total f = P.total g := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  rcases Nat.eq_zero_or_pos (P.weight w) with hz | hp
  · simp [hz]
  · rw [h w ⟨hw, hp⟩]

private theorem summand_le {xs : List W} (f : W → Nat) {w : W} (hw : w ∈ xs) :
    f w ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at hw
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hw with rfl | hx
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hx) (Nat.le_add_left _ _)

theorem Law.term_le (P : Law W) (f : W → Nat) {w : W} (hw : w ∈ P.worlds) :
    P.weight w * f w ≤ P.total f :=
  summand_le (fun u => P.weight u * f u) hw

private theorem exchange (xs : List W) (ys : List O) (f : W → O → Nat) :
    (xs.map (fun w => (ys.map (f w)).sum)).sum =
      (ys.map (fun y => (xs.map (fun w => f w y)).sum)).sum := by
  induction xs with
  | nil =>
    simp
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [← ih]
  | cons w xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (sum_add ys (f w) (fun y => (xs.map (fun x => f x y)).sum)).symm

private theorem mul_sum (xs : List W) (g : W → Nat) (k : Nat) :
    k * (xs.map g).sum = (xs.map (fun w => k * g w)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.mul_add, ih]

theorem Law.scale (P : Law W) (k : Nat) (f : W → Nat) :
    k * P.total f = P.total (fun w => k * f w) := by
  simp only [total, mul_sum, Nat.mul_left_comm k (P.weight _)]

theorem Law.swap (P : Law W) (Q : Law Y) (f : W → Y → Nat) :
    P.total (fun w => Q.total (f w)) = Q.total (fun y => P.total (fun w => f w y)) := by
  simp only [total, mul_sum]
  rw [exchange P.worlds Q.worlds (fun w y => P.weight w * (Q.weight y * f w y))]
  simp only [Nat.mul_left_comm (P.weight _) (Q.weight _)]

private def unique [DecidableEq O] : List O → List O
  | [] => []
  | y :: ys => if y ∈ ys then unique ys else y :: unique ys

private theorem unique_spec [DecidableEq O] (ys : List O) :
    (unique ys).Nodup ∧ ∀ y, y ∈ unique ys ↔ y ∈ ys := by
  induction ys with
  | nil => simp [unique]
  | cons y ys ih =>
    rw [unique]
    split
    · rename_i hy
      refine ⟨ih.1, fun x => ?_⟩
      rw [ih.2, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (by rintro rfl; exact hy) id⟩
    · simp [List.nodup_cons, ih.1, ih.2, *]

private theorem singleton_sum [DecidableEq O] (ys : List O) (x : O) (k : Nat)
    (h : ys.Nodup) :
    (ys.map (fun y => if x = y then k else 0)).sum = if x ∈ ys then k else 0 := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rcases List.nodup_cons.mp h with ⟨hn, hd⟩
    by_cases he : x = y
    · subst x
      simp [ih hd, hn]
    · simp [ih hd, he]

def Law.risk (P : Law W) (obs : W → O) (c : W → A → Nat) (π : O → A) : Nat :=
  P.total fun w => c w (π (obs w))

/-- Weight is zero off the class. No conditional division is needed. -/
def Law.fiber [DecidableEq O] (P : Law W) (obs : W → O) (x : O) : Law W :=
  ⟨P.worlds, fun w => if obs w = x then P.weight w else 0⟩

def Law.score [DecidableEq O] (P : Law W) (obs : W → O) (c : W → A → Nat)
    (x : O) (a : A) : Nat :=
  (P.fiber obs x).total fun w => c w a

/-- One entry per different transcript. The scores already include the weights. -/
def Law.classes [DecidableEq O] (P : Law W) (obs : W → O) : Law O :=
  ⟨unique (P.worlds.map obs), fun _ => 1⟩

theorem Law.in_classes [DecidableEq O] (P : Law W) (obs : W → O) (x : O) :
    x ∈ (P.classes obs).worlds ↔ ∃ w ∈ P.worlds, obs w = x :=
  ((unique_spec _).2 x).trans List.mem_map

/-- Rewrite the cost of an arbitrary policy as the sum of its class costs. -/
theorem Law.partition [DecidableEq O] (P : Law W) (obs : W → O) (c : W → A → Nat)
    (π : O → A) :
    P.risk obs c π = (P.classes obs).total (fun x => P.score obs c x (π x)) := by
  simp only [risk, total, classes, score, fiber, Nat.one_mul]
  rw [← exchange P.worlds (unique (P.worlds.map obs))
      (fun w x => (if obs w = x then P.weight w else 0) * c w (π x))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  have h := unique_spec (P.worlds.map obs)
  have hm := (h.2 (obs w)).mpr (List.mem_map.mpr ⟨w, hw, rfl⟩)
  rw [← if_pos hm (t := P.weight w * c w (π (obs w))) (e := 0), ← singleton_sum _ _ _ h.1]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  by_cases he : obs w = x <;> simp [he]

/-- A finite search, including the designated first alternative. -/
def select (f : A → Nat) (a : A) : List A → A
  | [] => a
  | b :: bs =>
      let r := select f a bs
      if f b ≤ f r then b else r

theorem select_le (f : A → Nat) (a : A) (bs : List A) (b : A) (hb : b ∈ a :: bs) :
    f (select f a bs) ≤ f b := by
  induction bs with
  | nil =>
    simp only [List.mem_singleton] at hb
    simp [hb, select]
  | cons x xs ih =>
    simp only [List.mem_cons] at hb
    have h : b = x ∨ b ∈ a :: xs := by simp only [List.mem_cons]; exact or_left_comm.mp hb
    simp only [select]
    split <;> rcases h with rfl | hm
    · exact Nat.le_refl _
    · exact Nat.le_trans (by assumption) (ih hm)
    · omega
    · exact ih hm

variable [Nonempty A]

private theorem has_min (f : A → Nat) : ∃ a, ∀ b, f a ≤ f b := by
  classical
  have go (n : Nat) (h : ∃ a, f a = n) : ∃ a, ∀ b, f a ≤ f b := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      obtain ⟨a, rfl⟩ := h
      by_cases hm : ∃ b, f b < f a
      · obtain ⟨b, hb⟩ := hm
        exact ih _ hb ⟨b, rfl⟩
      · exact ⟨a, fun b => Nat.le_of_not_lt (fun hb => hm ⟨b, hb⟩)⟩
  exact go _ ⟨Classical.choice ‹Nonempty A›, rfl⟩

noncomputable def argmin (f : A → Nat) : A := Classical.choose (has_min f)

noncomputable def least (f : A → Nat) : Nat := f (argmin f)

theorem least_le (f : A → Nat) (a : A) : least f ≤ f a :=
  Classical.choose_spec (has_min f) a

theorem least_iff (f : A → Nat) (a : A) : f a = least f ↔ ∀ b, f a ≤ f b :=
  ⟨fun he b => he.symm ▸ least_le f b, fun h => Nat.le_antisymm (h _) (least_le f a)⟩

theorem Law.total_const (P : Law W) (k : Nat) :
    P.total (fun _ => k) = P.mass * k := by
  obtain ⟨xs, m⟩ := P
  simp only [mass, total, Nat.mul_one]
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.add_mul, ih]

/-- Subtraction is exact because the comparison holds on the support. -/
theorem Law.split (P : Law W) {f g : W → Nat} (h : ∀ w, P.live w → f w ≤ g w) :
    P.total g = P.total f + P.total (fun w => g w - f w) := by
  rw [← total_add]
  exact P.total_congr (fun w hw => (Nat.add_sub_of_le (h w hw)).symm)

theorem Law.total_le (P : Law W) {f g : W → Nat} (h : ∀ w, P.live w → f w ≤ g w) :
    P.total f ≤ P.total g := by
  rw [P.split h]
  exact Nat.le_add_right _ _

theorem Law.total_eq_iff (P : Law W) {f g : W → Nat} (h : ∀ w, P.live w → f w ≤ g w) :
    P.total g = P.total f ↔ ∀ w, P.live w → g w = f w := by
  refine ⟨fun he w hw => ?_, P.total_congr⟩
  have hz : P.total (fun w => g w - f w) = 0 := by
    have hs := P.split h
    omega
  have hu := (P.total_zero_iff _).mp hz w hw
  have hl := h w hw
  omega

/-- The benchmark may choose after learning the entire world. -/
noncomputable def Law.oracle (P : Law W) (c : W → A → Nat) : Nat :=
  P.total (fun w => least (c w))

theorem Law.oracle_le (P : Law W) (c : W → A → Nat) (a : W → A) :
    P.oracle c ≤ P.total (fun w => c w (a w)) :=
  P.total_le (fun w _ => least_le (c w) _)

theorem Law.oracle_iff (P : Law W) (c : W → A → Nat) (a : W → A) :
    P.total (fun w => c w (a w)) = P.oracle c ↔
      ∀ w, P.live w → ∀ b, c w (a w) ≤ c w b := by
  unfold oracle
  rw [P.total_eq_iff (fun w _ => least_le (c w) (a w))]
  simp only [least_iff]

variable [DecidableEq O]

/-- The sum of class minima. -/
noncomputable def Law.value (P : Law W) (obs : W → O) (c : W → A → Nat) : Nat :=
  (P.classes obs).oracle (P.score obs c)

noncomputable def Law.best (P : Law W) (obs : W → O) (c : W → A → Nat) (x : O) : A :=
  argmin (P.score obs c x)

/-- Universal lower bound, even if the controller knows the law exactly. -/
theorem Law.bound (P : Law W) (obs : W → O) (c : W → A → Nat) (π : O → A) :
    P.value obs c ≤ P.risk obs c π := by
  rw [P.partition]
  exact (P.classes obs).oracle_le _ π

theorem Law.optimal_iff (P : Law W) (obs : W → O) (c : W → A → Nat) (π : O → A) :
    P.risk obs c π = P.value obs c ↔
      ∀ x ∈ (P.classes obs).worlds, ∀ b, P.score obs c x (π x) ≤ P.score obs c x b := by
  rw [P.partition, value, (P.classes obs).oracle_iff _ π]
  simp [live, classes]

/-- A single rule attains every class minimum simultaneously. -/
theorem Law.attain (P : Law W) (obs : W → O) (c : W → A → Nat) :
    P.risk obs c (P.best obs c) = P.value obs c := by
  rw [P.partition]
  rfl

theorem Law.finite_attain (P : Law W) (obs : W → O) (c : W → A → Nat)
    (a : A) (bs : List A) (cover : ∀ b, b ∈ a :: bs) :
    P.risk obs c (fun x => select (P.score obs c x) a bs) = P.value obs c := by
  apply (P.optimal_iff _ _ _).mpr
  exact fun _ _ b => select_le _ _ _ _ (cover b)

/-- Even rules written on latent traces are covered if they cannot distinguish
two positive worlds with the same transcript. -/
theorem Law.measurable_bound (P : Law W) (obs : W → O) (c : W → A → Nat) (a : W → A)
    (h : ∀ w, P.live w → ∀ v, P.live v → obs w = obs v → a w = a v) :
    P.value obs c ≤ P.total (fun w => c w (a w)) := by
  classical
  have ex (x : O) : ∃ b, ∀ w, P.live w → obs w = x → b = a w := by
    by_cases hx : ∃ v, P.live v ∧ obs v = x
    · obtain ⟨v, hv, rfl⟩ := hx
      exact ⟨a v, fun w hw he => h v hv w hw he.symm⟩
    · exact ⟨Classical.choice ‹Nonempty A›, fun w hw he => (hx ⟨w, hw, he⟩).elim⟩
  obtain ⟨π, hπ⟩ := Classical.axiomOfChoice ex
  apply Nat.le_trans (P.bound obs c π)
  exact Nat.le_of_eq (P.total_congr (fun w hw => congrArg (c w) (hπ _ w hw rfl)))

/-- Independent randomization may correlate all decisions in a rule. -/
theorem Law.lottery (P : Law W) (obs : W → O) (c : W → A → Nat)
    (seeds : Law S) (π : S → O → A) :
    seeds.mass * P.value obs c ≤ seeds.total (fun s => P.risk obs c (π s)) ∧
    (seeds.total (fun s => P.risk obs c (π s)) = seeds.mass * P.value obs c ↔
      ∀ s, seeds.live s → P.risk obs c (π s) = P.value obs c) := by
  rw [← seeds.total_const]
  exact ⟨seeds.total_le (fun s _ => P.bound obs c (π s)),
         seeds.total_eq_iff (fun s _ => P.bound obs c (π s))⟩

/-- Subtracting any policy-independent baseline shifts the optimum by that
same amount. The two minimizers may break ties differently. -/
theorem Law.shift (P : Law W) (obs : W → O) (c g : W → A → Nat) (k : Nat)
    (h : ∀ π, P.risk obs c π = k + P.risk obs g π) :
    P.value obs c = k + P.value obs g := by
  have lo := P.bound obs g (P.best obs c)
  have hi := P.bound obs c (P.best obs g)
  rw [h, P.attain] at hi
  have he := h (P.best obs c)
  rw [P.attain] at he
  omega

noncomputable def excess (c : W → A → Nat) (w : W) (a : A) : Nat :=
  c w a - least (c w)

/-- The minimum excess is itself a classwise optimization problem. -/
theorem Law.regret (P : Law W) (obs : W → O) (c : W → A → Nat) :
    P.value obs c = P.oracle c + P.value obs (excess c) := by
  apply P.shift
  intro π
  exact P.split (fun w _ => least_le (c w) (π (obs w)))

theorem Law.oracle_bound (P : Law W) (obs : W → O) (c : W → A → Nat) :
    P.oracle c ≤ P.value obs c := by
  rw [P.regret]
  exact Nat.le_add_right _ _

/-- Every positive world in a transcript must have a common minimizer.
Pairwise intersection alone would be insufficient. -/
theorem Law.oracle_tie_iff (P : Law W) (obs : W → O) (c : W → A → Nat) :
    P.value obs c = P.oracle c ↔
      ∀ x, ∃ a, ∀ w, P.live w → obs w = x → ∀ b, c w a ≤ c w b := by
  constructor
  · intro he x
    have h := (P.oracle_iff c (fun w => P.best obs c (obs w))).mp ((P.attain obs c).trans he)
    exact ⟨P.best obs c x, by rintro w hw rfl; exact h w hw⟩
  · intro h
    obtain ⟨π, hπ⟩ := Classical.axiomOfChoice h
    have he : P.risk obs c π = P.oracle c :=
      (P.oracle_iff c (fun w => π (obs w))).mpr (fun w hw => hπ _ w hw rfl)
    exact Nat.le_antisymm (Nat.le_trans (P.bound obs c π) (Nat.le_of_eq he))
      (P.oracle_bound obs c)

theorem Law.oracle_strict_iff (P : Law W) (obs : W → O) (c : W → A → Nat) :
    P.oracle c < P.value obs c ↔
      ∃ x, ∀ a, ∃ w, P.live w ∧ obs w = x ∧ ∃ b, c w b < c w a := by
  have hm := P.oracle_bound obs c
  rw [show P.oracle c < P.value obs c ↔ P.value obs c ≠ P.oracle c by omega]
  simp only [Ne, P.oracle_tie_iff obs c, Classical.not_forall, not_exists, Classical.not_imp,
    Nat.not_le, exists_prop]

/-- A conflict certificate. Every common action pays one of the two gaps.
No uniqueness of the optimal actions is required. -/
theorem Law.conflict (P : Law W) (obs : W → O) (c : W → A → Nat) {u v : W}
    (hu : u ∈ P.worlds) (hv : v ∈ P.worlds) (he : obs u = obs v) (du dv : Nat)
    (h : ∀ a, du ≤ excess c u a ∨ dv ≤ excess c v a) :
    P.oracle c + min (P.weight u * du) (P.weight v * dv) ≤ P.value obs c := by
  rw [P.regret obs c]
  apply Nat.add_le_add_left
  let π := P.best obs (excess c)
  rw [← P.attain]
  let g := fun w => excess c w (π (obs w))
  change _ ≤ P.total g
  rcases h (π (obs u)) with hlu | hlv
  · exact Nat.le_trans (Nat.min_le_left _ _)
      (Nat.le_trans (Nat.mul_le_mul_left _ hlu) (P.term_le g hu))
  · rw [he] at hlv
    exact Nat.le_trans (Nat.min_le_right _ _)
      (Nat.le_trans (Nat.mul_le_mul_left _ hlv) (P.term_le g hv))

/-! ## Refinement of arbitrary transcripts -/

variable [DecidableEq Y]

/-- An information comparison depends only on positive worlds. -/
def Law.refines (P : Law W) (rich : W → Y) (obs : W → O) : Prop :=
  ∀ u, P.live u → ∀ v, P.live v → rich u = rich v → obs u = obs v

theorem Law.dominance (P : Law W) (obs : W → O) (rich : W → Y)
    (h : P.refines rich obs) (c : W → A → Nat) :
    P.value rich c ≤ P.value obs c := by
  rw [← P.attain obs c]
  exact P.measurable_bound rich c (fun w => P.best obs c (obs w))
    (fun u hu v hv he => congrArg _ (h u hu v hv he))

/-- Conversely, any two distinct actions suffice to expose a missing bit.
Thus testing all binary cost tables already detects the refinement order. -/
theorem Law.dominance_iff (P : Law W) (obs : W → O) (rich : W → Y)
    {a b : A} (hab : a ≠ b) :
    (∀ c : W → A → Nat, P.value rich c ≤ P.value obs c) ↔ P.refines rich obs := by
  classical
  refine ⟨?_, fun h c => P.dominance obs rich h c⟩
  intro h u hu v hv he
  apply Classical.byContradiction
  intro hd
  let π : O → A := fun x => if x = obs v then b else a
  let c : W → A → Nat := fun w x => if x = π (obs w) then 0 else 1
  have hz : P.risk obs c π = 0 := (P.total_zero_iff _).mpr (by simp [c])
  have hl := Nat.le_trans (h c) (P.bound obs c π)
  have heq : P.risk rich c (P.best rich c) = 0 := by rw [P.attain]; omega
  have ht := (P.total_zero_iff _).mp heq
  have hx := ht u hu
  have hy := ht v hv
  simp [c, π, he, hd] at hx hy
  exact hab (hx.symm.trans hy)

section Projection

variable (P : Law W) (obs : W → O) (rich : W → Y) (project : Y → O)
    (recover : ∀ w, P.live w → project (rich w) = obs w) (c : W → A → Nat)

include recover

/-- Regard the finer transcripts as worlds, with their already weighted
scores as costs. The coarser controller only sees their projection. -/
theorem Law.coarsen :
    P.value obs c = (P.classes rich).value project (P.score rich c) := by
  have same (π : O → A) :
      P.risk obs c π = (P.classes rich).risk project (P.score rich c) π := by
    have copy : P.risk obs c π = P.risk rich c (π ∘ project) := by
      apply P.total_congr
      intro w hw
      simp [recover w hw]
    rw [copy, P.partition]
    rfl
  have h₁ := P.bound obs c ((P.classes rich).best project (P.score rich c))
  have h₂ := (P.classes rich).bound project (P.score rich c) (P.best obs c)
  rw [same, Law.attain] at h₁
  rw [← same, P.attain] at h₂
  exact Nat.le_antisymm h₁ h₂

/-- Exact information gain, including ties and partial revelation. -/
theorem Law.refinement_gain :
    P.value obs c = P.value rich c +
      (P.classes rich).value project (excess (P.score rich c)) := by
  rw [P.coarsen obs rich project recover]
  exact (P.classes rich).regret _ _

/-- One action per old transcript must minimize all *finer class scores* in
that transcript. Classes of zero mass impose no constraint. -/
theorem Law.refinement_tie_iff :
    P.value obs c = P.value rich c ↔
      ∀ x, ∃ a, ∀ y ∈ (P.classes rich).worlds, project y = x →
        ∀ b, P.score rich c y a ≤ P.score rich c y b := by
  rw [P.coarsen obs rich project recover]
  simpa only [live, classes, Nat.zero_lt_one, and_true] using
    (P.classes rich).oracle_tie_iff project (P.score rich c)

theorem Law.refinement_strict_iff :
    P.value rich c < P.value obs c ↔
      ∃ x, ∀ a, ∃ y ∈ (P.classes rich).worlds, project y = x ∧
        ∃ b, P.score rich c y b < P.score rich c y a := by
  rw [P.coarsen obs rich project recover]
  simpa only [live, classes, Nat.zero_lt_one, and_true] using
    (P.classes rich).oracle_strict_iff project (P.score rich c)

end Projection

end Routing.Decision
