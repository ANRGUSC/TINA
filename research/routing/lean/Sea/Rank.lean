import Sea.Cycles

/-!
# Storage required to make several sources full

Lists name sets of sources. Order and repetitions have no effect. A cover
is the least valid internally stable profile above the initial state with
those sources full. Its additional mass is a normalized, monotone,
submodular integer function. The proof uses lattice order and mass only.
No schedule or joint admission feasibility is assumed by the rank laws.
-/

namespace Pressure

variable {V : Type} {G : Net V} {x y : Q V} {e : V → Q V}
  {A B S : List V} {s : V}

def cover (x : Q V) (e : V → Q V) : List V → Q V
  | [] => x
  | i :: S => join (cover x e S) (e i)

def rank (G : Net V) (x : Q V) (e : V → Q V) (S : List V) : Nat :=
  mass G (cover x e S) - mass G x

theorem le_cover (x : Q V) (e : V → Q V) (S : List V) : Below x (cover x e S) := by
  induction S with
  | nil => exact .refl _
  | cons i S ih => exact ih.trans (le_join _ _)

theorem member_le_cover (x : Q V) (e : V → Q V) (hs : s ∈ S) :
    Below (e s) (cover x e S) := by
  induction S with
  | nil => simp at hs
  | cons i S ih =>
    rcases List.mem_cons.mp hs with rfl | h
    · exact fun _ => Nat.le_max_right _ _
    · exact (ih h).trans (le_join _ _)

theorem cover_le (xy : Below x y) (hy : ∀ i ∈ S, Below (e i) y) :
    Below (cover x e S) y := by
  induction S with
  | nil => exact xy
  | cons i S ih =>
    have left := ih (fun j h => hy j (List.mem_cons_of_mem _ h))
    have right := hy i (List.mem_cons_self ..)
    exact fun j => Nat.max_le.mpr ⟨left j, right j⟩

theorem cover_mono (x : Q V) (e : V → Q V) (h : A ⊆ B) :
    Below (cover x e A) (cover x e B) :=
  cover_le (le_cover x e B) (fun _ hi => member_le_cover x e (h hi))

theorem cover_congr (x : Q V) (e : V → Q V) (h : ∀ i, i ∈ A ↔ i ∈ B) :
    cover x e A = cover x e B :=
  (cover_mono x e (fun i => (h i).mp)).antisymm (cover_mono x e (fun i => (h i).mpr))

theorem cover_duplicate (x : Q V) (e : V → Q V) (h : s ∈ S) :
    cover x e (s :: S) = cover x e S := by
  apply cover_congr
  intro i
  rw [List.mem_cons]
  exact ⟨fun hi => hi.elim (fun eq => eq.symm ▸ h) id, Or.inr⟩

theorem cover_append (x : Q V) (e : V → Q V) (A B : List V) :
    cover x e (A ++ B) = join (cover x e A) (cover x e B) := by
  apply Below.antisymm
  · apply cover_le ((le_cover x e A).trans (le_join _ _))
    intro i hi
    rcases List.mem_append.mp hi with ha | hb
    · exact (member_le_cover x e ha).trans (le_join _ _)
    · exact (member_le_cover x e hb).trans (fun _ => Nat.le_max_right _ _)
  · intro i
    exact Nat.max_le.mpr ⟨cover_mono x e (List.subset_append_left A B) i,
      cover_mono x e (List.subset_append_right A B) i⟩

/-- A singleton increment is the same whether it is prepended or appended. -/
theorem cover_insert (x : Q V) (e : V → Q V) (A : List V) (s : V) :
    cover x e (A ++ [s]) = join (cover x e A) (e s) := by
  change cover x e (A ++ [s]) = cover x e (s :: A)
  exact cover_congr x e (fun i => by simp [or_comm])

section
variable [DecidableEq V]

theorem peak_family (G : Net V) : ∃ e : V → Q V, ∀ i, Peak G i (e i) :=
  ⟨fun i => Classical.choose (peak_exists G i), fun i => Classical.choose_spec (peak_exists G i)⟩

theorem cover_valid (ep : ∀ i, Peak G i (e i)) (vx : Below x G.cap) (S : List V) :
    Below (cover x e S) G.cap :=
  cover_le vx (fun i _ => (ep i).valid)

theorem cover_stable (ep : ∀ i, Peak G i (e i)) (sx : Stable G false x) (S : List V) :
    Stable G false (cover x e S) := by
  induction S with
  | nil => exact sx
  | cons i S ih => exact ih.joined (ep i).stable

theorem cover_full (ep : ∀ i, Peak G i (e i)) (vx : Below x G.cap) (hi : s ∈ S) :
    cover x e S s = G.cap s := by
  have h := member_le_cover x e hi s
  rw [(ep s).full] at h
  exact Nat.le_antisymm (cover_valid ep vx S s) h

theorem cover_least (ep : ∀ i, Peak G i (e i)) (vy : Below y G.cap)
    (sy : Stable G false y) (xy : Below x y) (full : ∀ i ∈ S, y i = G.cap i) :
    Below (cover x e S) y :=
  cover_le xy (fun i hi => (ep i).least vy sy (full i hi))

/-- Exact minimum extra mass, with the cover itself as witness. -/
theorem rank_minimum (ep : ∀ i, Peak G i (e i)) (vx : Below x G.cap)
    (sx : Stable G false x) (S : List V) :
    let feasible := fun q : Q V => Below q G.cap ∧ Stable G false q ∧
      Below x q ∧ ∀ i ∈ S, q i = G.cap i
    feasible (cover x e S) ∧
    ∀ q, feasible q → rank G x e S ≤ mass G q - mass G x := by
  refine ⟨⟨cover_valid ep vx S, cover_stable ep sx S, le_cover x e S,
    fun _ h => cover_full ep vx h⟩, ?_⟩
  rintro q ⟨vq,sq,xq,fq⟩
  exact Nat.sub_le_sub_right (mass_mono G (cover_least ep vq sq xq fq)) _

end

/-! ## Rank increments -/

theorem rank_empty (G : Net V) (x : Q V) (e : V → Q V) : rank G x e [] = 0 :=
  Nat.sub_self _

theorem rank_mono (G : Net V) (x : Q V) (e : V → Q V) (h : A ⊆ B) :
    rank G x e A ≤ rank G x e B :=
  Nat.sub_le_sub_right (mass_mono G (cover_mono x e h)) _

theorem rank_congr (G : Net V) (x : Q V) (e : V → Q V) (h : ∀ i, i ∈ A ↔ i ∈ B) :
    rank G x e A = rank G x e B := by
  rw [rank, rank, cover_congr x e h]

theorem rank_duplicate (G : Net V) (x : Q V) (e : V → Q V) (h : s ∈ S) :
    rank G x e (s :: S) = rank G x e S := by
  rw [rank, rank, cover_duplicate x e h]

theorem rank_room (G : Net V) (x : Q V) (e : V → Q V) (A : List V) (s : V) :
    rank G x e (A ++ [s]) - rank G x e A = room G (cover x e A) (e s) := by
  have h := mass_mono G (le_cover x e A)
  rw [rank, rank, cover_insert, room]
  omega

theorem rank_gain (G : Net V) (x : Q V) (e : V → Q V) (A : List V) (s : V) :
    rank G x e (A ++ [s]) - rank G x e A =
      mass G (fun i => e s i - cover x e A i) := by
  rw [rank_room, room]
  apply (Nat.sub_eq_iff_eq_add (mass_mono G (le_join _ _))).mpr
  unfold mass join
  induction G.nodes with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

theorem rank_diminishing (G : Net V) (x : Q V) (e : V → Q V) (h : A ⊆ B) (s : V) :
    rank G x e (B ++ [s]) - rank G x e B ≤
      rank G x e (A ++ [s]) - rank G x e A := by
  rw [rank_gain, rank_gain]
  exact mass_mono G (fun i => Nat.sub_le_sub_left (cover_mono x e h i) _)

/-! ## Union, intersection and the exact submodular deficit -/

variable [DecidableEq V]

/-- Intersection by membership. The left list may repeat a shared source. -/
def common (A B : List V) := A.filter fun i => decide (i ∈ B)

theorem mem_common : s ∈ common A B ↔ s ∈ A ∧ s ∈ B := by
  simp [common]

theorem cover_common_le (x : Q V) (e : V → Q V) (A B : List V) :
    Below (cover x e (common A B)) (meet (cover x e A) (cover x e B)) := by
  have left : common A B ⊆ A := fun _ h => (mem_common.mp h).1
  have right : common A B ⊆ B := fun _ h => (mem_common.mp h).2
  exact fun i => Nat.le_min.mpr ⟨cover_mono x e left i, cover_mono x e right i⟩

/-- Two disjoint sets of sources can fill the same downstream queues.
The missing mass between the intersection cover and the meet measures
precisely the failure of additivity. -/
theorem rank_defect (G : Net V) (x : Q V) (e : V → Q V) (A B : List V) :
    rank G x e A + rank G x e B =
      rank G x e (A ++ B) + rank G x e (common A B) +
        mass G (fun i => min (cover x e A i) (cover x e B i) - cover x e (common A B) i) := by
  have hx (S : List V) := mass_mono G (le_cover x e S)
  have baseA := hx A
  have baseB := hx B
  have baseU := hx (A ++ B)
  have baseI := hx (common A B)
  have identity :
      mass G (cover x e A) + mass G (cover x e B) =
        mass G (cover x e (A ++ B)) + mass G (cover x e (common A B)) +
        mass G (fun i => min (cover x e A i) (cover x e B i) - cover x e (common A B) i) := by
    rw [cover_append]
    unfold mass join
    induction G.nodes with
    | nil => rfl
    | cons i xs ih =>
      have h := cover_common_le x e A B i
      simp only [List.map_cons, List.sum_cons, meet] at h ⊢
      omega
  unfold rank
  omega

theorem rank_submodular (G : Net V) (x : Q V) (e : V → Q V) (A B : List V) :
    rank G x e (A ++ B) + rank G x e (common A B) ≤ rank G x e A + rank G x e B := by
  rw [rank_defect G x e A B]
  exact Nat.le_add_right _ _

theorem rank_tight_iff (G : Net V) (x : Q V) (e : V → Q V) (A B : List V) :
    rank G x e (A ++ B) + rank G x e (common A B) = rank G x e A + rank G x e B ↔
    cover x e (common A B) = meet (cover x e A) (cover x e B) := by
  rw [rank_defect G x e A B]
  let j := meet (cover x e A) (cover x e B)
  let k := cover x e (common A B)
  have hk : Below k j := cover_common_le x e A B
  have size : mass G k + mass G (fun i => j i - k i) = mass G j := by
    unfold mass
    induction G.nodes with
    | nil => rfl
    | cons i xs ih =>
      have := hk i
      simp only [List.map_cons, List.sum_cons]
      omega
  change _ = _ + mass G (fun i => j i - k i) ↔ k = j
  constructor
  · intro h
    exact eq_of_mass G hk (by omega)
  · intro h
    have same := congrArg (mass G) h
    omega

/-- A source can have zero marginal gain even before it is named. For
peak profiles this happens exactly when its queue is already full. -/
theorem rank_gain_pos (ep : ∀ i, Peak G i (e i)) (vx : Below x G.cap)
    (sx : Stable G false x) (A : List V) (s : V) :
    rank G x e A < rank G x e (A ++ [s]) ↔ cover x e A s < G.cap s := by
  have vc := cover_valid ep vx A
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro full
    have le := (ep s).least vc (cover_stable ep sx A) (Nat.le_antisymm (vc s) full)
    have heq : cover x e (A ++ [s]) = cover x e A := by
      rw [cover_insert]
      exact funext fun i => Nat.max_eq_left (le i)
    rw [rank, rank, heq] at h
    exact Nat.lt_irrefl _ h
  · intro room
    have up := cover_mono x e (List.subset_append_left A [s])
    have h := mass_mono G up
    have base := mass_mono G (le_cover x e A)
    have ne : mass G (cover x e A) ≠ mass G (cover x e (A ++ [s])) := by
      intro same
      have full := cover_full ep vx (show s ∈ A ++ [s] by simp)
      rw [← eq_of_mass G up same] at full
      omega
    unfold rank
    omega

end Pressure
