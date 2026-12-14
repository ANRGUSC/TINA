import Sea.Profiles

/-!
# Directed walks for the two equilibrium profiles

Forward labels start at the source capacity, pay the edge penalty and
are clipped to the receiver capacity. Backward labels start at an exit
penalty and add edge penalties. Only a bound strictly below a receiver's
capacity can constrain its predecessors.

The final two equivalences use zero and capacity as fallback values.
Their witnesses are finite walks even on graphs with directed cycles.
-/
namespace Pressure

variable {V : Type} {G : Net V} {s u v : V} {a h : Nat} {q e b : Q V}

/-- Label a walk from the source by forwarding its remaining pressure. -/
inductive SourceWalk (G : Net V) (s : V) : V → Nat → Prop
| start : SourceWalk G s s (G.cap s)
| hop {u v h a} (prior : SourceWalk G s u a) (edge : G.edge u v h) :
    SourceWalk G s v (min (G.cap v) (a - h))

/-- Cost of reaching an outlet, with room at each downstream queue. -/
inductive OutletWalk (G : Net V) : V → Nat → Prop
| exit {u h} (port : G.outlet u h) : OutletWalk G u h
| hop {u v h a} (edge : G.edge u v h) (suffix : OutletWalk G v a)
    (room : a < G.cap v) : OutletWalk G u (a + h)

theorem SourceWalk.le_cap (w : SourceWalk G s v a) : a ≤ G.cap v := by
  cases w with
  | start => exact Nat.le_refl _
  | hop => exact Nat.min_le_left _ _

variable [DecidableEq V]

theorem Stable.edge_bound {live : Bool} (st : Stable G live q) (edge : G.edge u v h) :
    min (G.cap v) (q u - h) ≤ q v := by
  by_cases room : q v < G.cap v
  · have := (stable_iff.mp st).1 u v h edge room
    omega
  · omega

/-- Every stable profile with full source dominates every forward label. -/
theorem SourceWalk.bound (w : SourceWalk G s v a) (st : Stable G false q)
    (full : q s = G.cap s) : a ≤ q v := by
  induction w with
  | start => exact Nat.le_of_eq full.symm
  | hop _ edge ih =>
    have := st.edge_bound edge
    omega

/-- Every profile stable with live exits lies below every outlet label. -/
theorem OutletWalk.bound (w : OutletWalk G v a) (st : Stable G true q) : q v ≤ a := by
  induction w with
  | exit port => exact (stable_iff.mp st).2 rfl _ _ port
  | hop edge _ room ih =>
    have := (stable_iff.mp st).1 _ _ _ edge (Nat.lt_of_le_of_lt ih room)
    omega

/-- A positive nonsource coordinate must have an incoming edge attaining it.
Otherwise reducing that coordinate alone would preserve stability. -/
theorem Peak.tight (p : Peak G s e) (diff : v ≠ s) (pos : 0 < e v) :
    ∃ u h, G.edge u v h ∧ e v = min (G.cap v) (e u - h) := by
  apply Classical.byContradiction
  intro absent
  have smaller : Below (dec e v) e := by
    intro i
    simp only [dec]
    split <;> omega
  have reduced : dec e v v = e v - 1 := by simp [dec]
  have st : Stable G false (dec e v) := by
    apply stable_iff.mpr
    refine ⟨?_, by simp⟩
    intro x y k edge room
    have lx := smaller x
    by_cases same : y = v
    · subst y
      have upper := p.stable.edge_bound edge
      have ne : e v ≠ min (G.cap v) (e x - k) := fun eq => absent ⟨x, k, edge, eq⟩
      have := p.valid v
      omega
    · have hy : dec e v y = e y := by simp [dec, same]
      have := (stable_iff.mp p.stable).1 x y k edge (by omega)
      omega
  have full : dec e v s = G.cap s := by simp [dec, Ne.symm diff, p.full]
  have := p.least (smaller.trans p.valid) st full v
  omega

theorem Peak.le_source (p : Peak G s e) (v : V) : e v ≤ G.cap s := by
  let q' : Q V := fun i => min (G.cap i) (G.cap s)
  have valid : Below q' G.cap := fun i => Nat.min_le_left _ _
  have st : Stable G false q' := by
    apply stable_iff.mpr
    refine ⟨?_, by simp⟩
    intro x y k _ room
    simp only [q'] at room ⊢
    omega
  exact Nat.le_trans (p.least valid st (by simp [q']) v) (Nat.min_le_right _ _)

/-- A tight predecessor has strictly larger occupancy, bounded by the source. -/
theorem Peak.attains {v : V} (p : Peak G s e) (pos : 0 < e v) : SourceWalk G s v (e v) := by
  by_cases root : v = s
  · subst v
    rw [p.full]
    exact .start
  obtain ⟨x, k, edge, eq⟩ := p.tight root pos
  rw [eq]
  exact .hop (Peak.attains p (v := x) (by omega)) edge
termination_by G.cap s - e v
decreasing_by
  have := p.le_source x
  have := G.positive edge
  omega

/-- Dually, a coordinate with room has a tight exit or a tight edge to a
receiver with room. Otherwise increasing it alone preserves stability. -/
theorem Base.tight (p : Base G b) (room : b v < G.cap v) :
    G.outlet v (b v) ∨ ∃ w h, G.edge v w h ∧ b w < G.cap w ∧ b v = b w + h := by
  apply Classical.byContradiction
  intro absent
  have larger : Below b (inc b v) := by
    intro i
    simp only [inc]
    split <;> omega
  have raised : inc b v v = b v + 1 := by simp [inc]
  have valid : Below (inc b v) G.cap := by
    intro i
    by_cases same : i = v
    · subst i
      omega
    · simpa [inc, same] using p.valid i
  obtain ⟨edges, exits⟩ := stable_iff.mp p.stable
  have st : Stable G true (inc b v) := by
    apply stable_iff.mpr
    constructor
    · intro x y k edge space
      have ly := larger y
      have spare := Nat.lt_of_le_of_lt ly space
      have old := edges x y k edge spare
      by_cases same : x = v
      · subst x
        have ne : b v ≠ b y + k := fun eq => absent (.inr ⟨y, k, edge, spare, eq⟩)
        omega
      · have lx : inc b v x = b x := by simp [inc, same]
        omega
    · intro on x k port
      have old := exits on x k port
      by_cases same : x = v
      · subst x
        have ne : b v ≠ k := fun eq => absent (.inl (by rw [eq]; exact port))
        omega
      · simpa [inc, same] using old
  have := p.greatest valid st v
  omega

/-- Following a tight outgoing edge strictly decreases occupancy. -/
theorem Base.attains {v : V} (p : Base G b) (room : b v < G.cap v) : OutletWalk G v (b v) := by
  rcases p.tight room with port | ⟨y, k, edge, spare, eq⟩
  · exact .exit port
  · rw [eq]
    exact .hop edge (Base.attains p spare) spare
termination_by b v
decreasing_by
  have := G.positive edge
  omega

/-- The peak at each vertex is the maximum of zero and the source labels.
The right hand side also certifies a candidate without a schedule. -/
theorem peak_iff_walks :
    Peak G s e ↔ ∀ v, (e v = 0 ∨ SourceWalk G s v (e v)) ∧
      ∀ a, a = 0 ∨ SourceWalk G s v a → a ≤ e v := by
  constructor
  · intro p x
    constructor
    · by_cases pos : 0 < e x
      · exact .inr (p.attains pos)
      · exact .inl (by omega)
    · rintro _ (rfl | w)
      · exact Nat.zero_le _
      · exact w.bound p.stable p.full
  · intro spec
    have valid : Below e G.cap := by
      intro x
      rcases (spec x).1 with zero | w
      · omega
      · exact w.le_cap
    have full := Nat.le_antisymm (valid s) ((spec s).2 _ (.inr .start))
    refine ⟨valid, ?_, full, ?_⟩
    · apply stable_iff.mpr
      refine ⟨?_, by simp⟩
      intro x y k edge room
      rcases (spec x).1 with zero | w
      · omega
      · have := (spec y).2 _ (.inr (.hop w edge))
        omega
    · intro r _ st atSource x
      rcases (spec x).1 with zero | w
      · omega
      · exact w.bound st atSource

/-- The recovery base at each vertex is the minimum of its capacity and
the admissible outlet costs. A full next queue supplies no upstream bound. -/
theorem base_iff_walks :
    Base G b ↔ ∀ v, (b v = G.cap v ∨ OutletWalk G v (b v)) ∧
      ∀ a, a = G.cap v ∨ OutletWalk G v a → b v ≤ a := by
  constructor
  · intro p x
    constructor
    · by_cases room : b x < G.cap x
      · exact .inr (p.attains room)
      · exact .inl (Nat.le_antisymm (p.valid x) (Nat.le_of_not_lt room))
    · rintro _ (rfl | w)
      · exact p.valid x
      · exact w.bound p.stable
  · intro spec
    refine ⟨fun x => (spec x).2 _ (.inl rfl), ?_, ?_⟩
    · apply stable_iff.mpr
      refine ⟨?_, fun _ x _ port => (spec x).2 _ (.inr (.exit port))⟩
      intro x y k edge room
      rcases (spec y).1 with full | w
      · omega
      · exact (spec x).2 _ (.inr (.hop edge w room))
    · intro r valid st x
      rcases (spec x).1 with full | w
      · rw [full]
        exact valid x
      · exact w.bound st

end Pressure
