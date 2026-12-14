import Sea.Subset
import Sea.Rank

/-! Priority optimization with unlimited offers and nonnegative integer values.
Saturate nested sets of sources from highest priority down. The resulting
single legal schedule meets every threshold bound simultaneously. -/

namespace Pressure

variable {V : Type} {G : Net V} {e : V → Q V} {x y : Q V} {is : List V}

/-- A source of value n contributes to precisely the first n levels. -/
def above (w : Q V) (t : Nat) (i : V) : Bool := decide (t < w i)

private theorem value_cap (G : Net V) (w : Q V) (i : V) : w i ≤ mass G w := by
  have aux (xs : List V) (hi : i ∈ xs) : w i ≤ (xs.map w).sum := by
    induction xs with
    | nil => simp at hi
    | cons j xs ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hi with rfl | mem
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih mem) (Nat.le_add_left _ _)
  exact aux G.nodes (G.complete i)

section
variable [DecidableEq V]

theorem Input.selector_bound (p : Input G x y is) (ep : ∀ i, Peak G i (e i))
    (vx : Below x G.cap) (sx : Stable G false x) (S : V → Bool) :
    (is.filter S).length ≤ rank G x e (G.nodes.filter S) :=
  p.subset_bound S (le_cover x e _) (cover_valid ep vx _) (cover_stable ep sx _)
    (fun i hi => cover_full ep vx (List.mem_filter.mpr ⟨G.complete i, hi⟩))

/-- Fill each listed source in turn, processing the list tail first.
The accepted offers all come from the list. Repeated sources are allowed. -/
theorem saturate_list (ep : ∀ i, Peak G i (e i)) (vx : Below x G.cap)
    (sx : Stable G false x) (S : List V) :
    ∃ js, Input G x (cover x e S) js ∧ js ⊆ S := by
  induction S with
  | nil => exact ⟨[], .refl, List.Subset.refl _⟩
  | cons i S ih =>
    obtain ⟨js, p, sub⟩ := ih
    have valid := cover_valid ep vx S
    have stable := cover_stable ep sx S
    obtain ⟨z, a, burst⟩ := burst_exists G i _ valid (room G (cover x e S) (e i))
    have atCover := ((ep i).burst valid stable burst).2.mpr (Nat.le_refl _)
    have finish := Input.of_fill burst.fill
    rw [atCover] at finish
    refine ⟨_, p.append finish, List.append_subset.mpr ⟨List.subset_cons_of_subset _ sub, ?_⟩⟩
    intro j mem
    exact List.mem_cons.mpr (.inl (List.mem_replicate.mp mem).2)

private theorem extend_cover (ep : ∀ i, Peak G i (e i)) (vx : Below x G.cap)
    (sx : Stable G false x) {A B : List V} (sub : A ⊆ B) :
    ∃ js, Input G (cover x e A) (cover x e B) js ∧ js ⊆ B := by
  have reset : cover (cover x e A) e B = cover x e B := by
    apply Below.antisymm
    · exact cover_le (cover_mono x e sub) (fun _ hi => member_le_cover x e hi)
    · exact cover_le ((le_cover x e A).trans (le_cover _ _ _))
        (fun _ hi => member_le_cover _ e hi)
  have p := saturate_list ep (cover_valid ep vx A) (cover_stable ep sx A) B
  rw [reset] at p
  exact p

/-- Start with the highest values and stop after all sources worth more
than t are full. The append operation preserves every higher count because
it cannot reduce it and the subset upper bound forbids increasing it. -/
theorem greedy_from (ep : ∀ i, Peak G i (e i)) (vx : Below x G.cap)
    (sx : Stable G false x) (w : Q V) (t : Nat) :
    ∃ js, Input G x (cover x e (G.nodes.filter (above w t))) js ∧
      js ⊆ G.nodes.filter (above w t) ∧
      ∀ b, t ≤ b → (js.filter (above w b)).length = rank G x e (G.nodes.filter (above w b)) := by
  by_cases top : mass G w ≤ t
  · have empty (b : Nat) (hb : t ≤ b) : G.nodes.filter (above w b) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i _
      have cap := value_cap G w i
      simp only [above, decide_eq_true_eq]
      omega
    refine ⟨[], ?_, List.nil_subset _, ?_⟩
    · rw [empty t (Nat.le_refl _)]
      exact .refl
    · intro b hb
      rw [empty b hb, rank_empty]
      rfl
  · obtain ⟨is, p, fromHigh, tight⟩ := greedy_from ep vx sx w (t + 1)
    have nested : G.nodes.filter (above w (t+1)) ⊆ G.nodes.filter (above w t) := by
      intro i hi
      simp only [List.mem_filter, above, decide_eq_true_eq] at hi ⊢
      exact ⟨hi.1, Nat.lt_trans (Nat.lt_succ_self t) hi.2⟩
    obtain ⟨js, q, rest⟩ := extend_cover ep vx sx nested
    have all := p.append q
    have sub : is ++ js ⊆ G.nodes.filter (above w t) :=
      List.append_subset.mpr ⟨fun _ hi => nested (fromHigh hi), rest⟩
    refine ⟨_, all, sub, ?_⟩
    intro b hb
    rcases Nat.eq_or_lt_of_le hb with same | higher
    · subst b
      have admitted : (is ++ js).filter (above w t) = is ++ js :=
        List.filter_eq_self.mpr (fun _ hi => (List.mem_filter.mp (sub hi)).2)
      rw [admitted, rank, all.mass_eq]
      omega
    · apply Nat.le_antisymm (all.selector_bound ep vx sx _)
      rw [List.filter_append, List.length_append, tight b higher]
      exact Nat.le_add_right _ _
termination_by mass G w - t
decreasing_by omega

theorem greedy_thresholds (ep : ∀ i, Peak G i (e i)) (vx : Below x G.cap)
    (sx : Stable G false x) (w : Q V) :
    ∃ js, Input G x (cover x e (G.nodes.filter (above w 0))) js ∧
      ∀ t, (js.filter (above w t)).length = rank G x e (G.nodes.filter (above w t)) := by
  obtain ⟨js, p, _, tight⟩ := greedy_from ep vx sx w 0
  exact ⟨js, p, fun t => tight t (Nat.zero_le _)⟩

end

private theorem sum_snoc (xs : List Nat) (a : Nat) : (xs ++ [a]).sum = xs.sum + a := by
  induction xs with
  | nil => simp
  | cons b xs ih => simp [ih, Nat.add_assoc]

private theorem value_step (w : Q V) (js : List V) (k : Nat) :
    (js.map (fun i => min (w i) (k + 1))).sum =
      (js.map (fun i => min (w i) k)).sum + (js.filter (above w k)).length := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, above, decide_eq_true_eq]
    split
    · simp only [List.length_cons]
      omega
    · omega

/-- Count the contribution of each admitted offer one unit at a time. -/
theorem weight_layers (w : Q V) (js : List V) (m : Nat) (cap : ∀ i, w i ≤ m) :
    (js.map w).sum = ((List.range m).map (fun t => (js.filter (above w t)).length)).sum := by
  have layers (k : Nat) : (js.map (fun i => min (w i) k)).sum =
      ((List.range k).map (fun t => (js.filter (above w t)).length)).sum := by
    induction k with
    | zero => simp [List.map_const', List.sum_replicate_nat]
    | succ k ih =>
      rw [value_step, ih, List.range_succ, List.map_append, List.map_singleton, sum_snoc]
  have all : (fun i => min (w i) m) = w := funext fun i => Nat.min_eq_left (cap i)
  simpa only [all] using layers m

/-- The value of unlimited-demand priority admission, expressed as a
finite sum of the ranks of the upper level sets of the values. -/
def priority_value (G : Net V) (x : Q V) (e : V → Q V) (w : Q V) : Nat :=
  ((List.range (mass G w)).map (fun t => rank G x e (G.nodes.filter (above w t)))).sum

variable [DecidableEq V]

theorem Input.priority_bound (p : Input G x y is) (ep : ∀ i, Peak G i (e i))
    (vx : Below x G.cap) (sx : Stable G false x) (w : Q V) :
    (is.map w).sum ≤ priority_value G x e w := by
  rw [weight_layers w is _ (value_cap G w), priority_value]
  induction List.range (mass G w) with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (p.selector_bound ep vx sx (above w t)) ih

theorem greedy_value (ep : ∀ i, Peak G i (e i)) (vx : Below x G.cap)
    (sx : Stable G false x) (w : Q V) :
    ∃ js, Input G x (cover x e (G.nodes.filter (above w 0))) js ∧
      (js.map w).sum = priority_value G x e w := by
  obtain ⟨js, p, tight⟩ := greedy_thresholds ep vx sx w
  refine ⟨js, p, ?_⟩
  rw [weight_layers w js _ (value_cap G w), priority_value]
  simp only [tight]

/-- A stable legal history maximizes the total admitted value over all
legal histories, including competitors that end before settlement. -/
theorem greedy_optimal (ep : ∀ i, Peak G i (e i)) (vx : Below x G.cap)
    (sx : Stable G false x) (w : Q V) :
    ∃ y js, Input G x y js ∧ Stable G false y ∧
      ∀ ⦃z ls⦄, Input G x z ls → (ls.map w).sum ≤ (js.map w).sum := by
  obtain ⟨js, p, value⟩ := greedy_value ep vx sx w
  refine ⟨_, js, p, cover_stable ep sx _, ?_⟩
  intro z ls other
  rw [value]
  exact other.priority_bound ep vx sx w

end Pressure
