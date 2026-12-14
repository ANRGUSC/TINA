import Sea.Pressure

/-! Queue mass, the quadratic energy bound, and existence of a stable schedule. -/
namespace Pressure

variable {V : Type} {G : Net V} {q r : Q V} {live : Bool} {n : Nat}

theorem mass_mono (G : Net V) (h : Below q r) : mass G q ≤ mass G r := by
  unfold mass
  induction G.nodes with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h i) ih

/-- Only one summand changes. Both sums include it exactly once. -/
theorem mass_change (G : Net V) (s : V) (h : ∀ i, i ≠ s → q i = r i) :
    mass G q + r s = mass G r + q s := by
  have aux (xs : List V) (nd : xs.Nodup) (mem : s ∈ xs) :
      (xs.map q).sum + r s = (xs.map r).sum + q s := by
    induction xs with
    | nil => simp at mem
    | cons i xs ih =>
      obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
      simp only [List.map_cons, List.sum_cons]
      by_cases e : i = s
      · subst i
        have same : xs.map q = xs.map r :=
          List.map_congr_left fun j hj => h j (fun hj' => fresh (hj' ▸ hj))
        rw [same]
        omega
      · have rest := ih nd' ((List.mem_cons.mp mem).resolve_left (Ne.symm e))
        rw [h i e]
        omega
  exact aux G.nodes G.distinct (G.complete s)

variable [DecidableEq V]

theorem mass_inc (G : Net V) (q : Q V) (s : V) : mass G (inc q s) = mass G q + 1 := by
  have balance := mass_change (q := inc q s) (r := q) G s (fun i hi => by simp [inc, hi])
  rw [show inc q s s = q s + 1 by simp [inc]] at balance
  omega

theorem eq_of_mass (G : Net V) (h : Below q r) (he : mass G q = mass G r) : q = r := by
  funext i
  rcases Nat.eq_or_lt_of_le (h i) with same | less
  · exact same
  · have h' : Below (inc q i) r := by
      intro j
      by_cases same : j = i
      · subst j
        simpa [inc] using less
      · simpa [inc, same] using h j
    have impossible := mass_mono G h'
    rw [mass_inc, he] at impossible
    omega

private theorem inc_after_dec (hu : 0 < q u) : inc (dec q u) u = q := by
  funext i
  by_cases hi : i = u
  · subst i
    simp [inc, dec]
    omega
  · simp [inc, dec, hi]

theorem mass_dec (G : Net V) (hu : 0 < q u) : mass G (dec q u) + 1 = mass G q := by
  rw [← mass_inc G (dec q u) u, inc_after_dec hu]

theorem mass_hop (G : Net V) (v : V) (hu : 0 < q u) :
    mass G (inc (dec q u) v) = mass G q := by
  rw [mass_inc, mass_dec G hu]

theorem energy_inc (G : Net V) (q : Q V) (s : V) :
    energy G (inc q s) = energy G q + 2 * q s + 1 := by
  have balance := mass_change (q := fun i => inc q s i * inc q s i)
    (r := fun i => q i * q i) G s (fun i hi => by simp [inc, hi])
  change energy G (inc q s) + q s * q s =
    energy G q + inc q s s * inc q s s at balance
  rw [show inc q s s = q s + 1 by simp [inc], Nat.add_mul, Nat.mul_add,
      Nat.mul_one, Nat.one_mul] at balance
  omega

theorem energy_dec (G : Net V) (hu : 0 < q u) :
    energy G (dec q u) + 2 * q u = energy G q + 1 := by
  have e := energy_inc G (dec q u) u
  rw [inc_after_dec hu, show dec q u u = q u - 1 by simp [dec]] at e
  omega

/-- A hop spans a gap of at least two, so the loss at its source
strictly exceeds the gain at its destination. -/
theorem step_energy (h : Step G live q r) : energy G r < energy G q := by
  cases h with
  | @hop u v k edge _ gate =>
    have positive := G.positive edge
    have ne : v ≠ u := by
      intro e
      subst v
      omega
    have drop := energy_dec (q := q) (u := u) G (by omega)
    rw [energy_inc, show dec q u v = q v by simp [dec, ne]]
    omega
  | @out u k _ _ gate =>
    have drop := energy_dec (q := q) (u := u) G (by omega)
    omega

theorem step_mass_cases (h : Step G live q r) :
    mass G r = mass G q ∨ live = true ∧ mass G r + 1 = mass G q := by
  cases h with
  | hop _ _ gate => exact .inl (mass_hop G _ (by omega))
  | out openExit _ gate => exact .inr ⟨openExit, mass_dec G (by omega)⟩

theorem step_mass (h : Step G live q r) : mass G r ≤ mass G q := by
  rcases step_mass_cases h with same | ⟨_, drop⟩ <;> omega

theorem run_mass (h : Run G live q r n) : mass G r + n = mass G q := by
  induction h with
  | refl => rfl
  | more step _ ih =>
    have le := step_mass step
    omega

theorem closed_count (h : Run G false q r n) : n = 0 := by
  induction h with
  | refl => rfl
  | more step _ ih =>
    rcases step_mass_cases step with same | ⟨bad, _⟩
    · omega
    · cases bad

/-- In contrast to the exit count in Run, k counts every transition. -/
inductive Walk (G : Net V) (live : Bool) : Q V → Q V → Nat → Prop
| refl {q : Q V} : Walk G live q q 0
| more {q r z : Q V} {k : Nat} (step : Step G live q r) (tail : Walk G live r z k) :
    Walk G live q z (k + 1)

theorem walk_energy {k : Nat} (w : Walk G live q r k) :
    energy G r + k ≤ energy G q := by
  induction w with
  | refl => exact Nat.le_refl _
  | more step _ ih =>
    have drop := step_energy step
    omega

theorem run_steps_bound (h : Run G live q r n) :
    ∃ k, Walk G live q r k ∧ n ≤ k ∧ energy G r + k ≤ energy G q := by
  induction h with
  | refl => exact ⟨0, .refl, Nat.le_refl _, Nat.le_refl _⟩
  | more step _ ih =>
    obtain ⟨k, w, le, _⟩ := ih
    refine ⟨k + 1, .more step w, ?_, walk_energy (.more step w)⟩
    rcases step_mass_cases step with same | ⟨_, drop⟩ <;> omega

theorem settle_exists (G : Net V) (live : Bool) (q : Q V) :
    ∃ r n, Run G live q r n ∧ Stable G live r := by
  by_cases next : ∃ r, Step G live q r
  · obtain ⟨r, step⟩ := next
    obtain ⟨z, n, tail, stable⟩ := settle_exists G live r
    exact ⟨z, _, .more step tail, stable⟩
  · exact ⟨q, 0, .refl, fun r step => next ⟨r, step⟩⟩
termination_by energy G q
decreasing_by exact step_energy step

end Pressure
