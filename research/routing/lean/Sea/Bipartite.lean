import Sea.Admission

/-!
# Every finite set system as a pressure network

A left vertex represents a set. A right vertex represents a ground element.
At the live equilibrium each left queue holds one packet, and all right
queues are empty. With the exits shut, requiring some left queues to be
full uses one additional place at each and one place at every distinct
neighbor. No restriction on the incidence matrix is needed.
-/

namespace Pressure.Bipartite

open Sum

/-- Finite index types may be empty. Rows or columns may coincide. -/
structure Graph (I J : Type) where
  left : List I
  right : List J
  leftDistinct : left.Nodup
  rightDistinct : right.Nodup
  leftAll : ∀ i, i ∈ left
  rightAll : ∀ j, j ∈ right
  link : I → J → Bool

variable {I J : Type} (G : Graph I J)

/-- Left exits have threshold one. Right exits have threshold zero. -/
def base : Q (I ⊕ J)
  | inl _ => 1
  | inr _ => 0

/-- All queues hold two packets. Internal links go only from left to right. -/
def net : Net (I ⊕ J) where
  nodes := G.left.map inl ++ G.right.map inr
  distinct := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr ?_, List.pairwise_map.mpr ?_, ?_⟩
    · simpa only [ne_eq, inl.injEq] using G.leftDistinct
    · simpa only [ne_eq, inr.injEq] using G.rightDistinct
    · intro u hu v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      simp
  complete := by
    intro v
    cases v with
    | inl i => exact List.mem_append_left _ (List.mem_map_of_mem (G.leftAll i))
    | inr j => exact List.mem_append_right _ (List.mem_map_of_mem (G.rightAll j))
  cap := fun _ => 2
  edge := fun u v h => ∃ i j, u = inl i ∧ v = inr j ∧ h = 1 ∧ G.link i j = true
  positive := by rintro _ _ _ ⟨_,_,_,_,rfl,_⟩; decide
  outlet := fun u h => h = base u

def neighbors (S : List I) := G.right.filter fun j => S.any (fun i => G.link i j)

theorem mem_neighbors (S : List I) (j : J) :
    j ∈ neighbors G S ↔ ∃ i ∈ S, G.link i j = true := by
  simp [neighbors, G.rightAll, List.any_eq_true]

theorem neighbors_distinct (S : List I) : (neighbors G S).Nodup :=
  G.rightDistinct.filter _

variable [DecidableEq I] [DecidableEq J]

theorem base_profile : Base (net G) base := by
  constructor
  · intro v
    cases v <;> simp [net, base]
  · apply stable_iff.mpr
    constructor
    · rintro _ _ _ ⟨i,j,rfl,rfl,rfl,_⟩ _
      exact Nat.le_refl _
    · rintro _ _ _ rfl
      exact Nat.le_refl _
  · intro q _ st v
    exact (stable_iff.mp st).2 rfl v (base v) rfl

/-- The isolated-source peak is measured from the empty state. -/
def profile (i : I) : Q (I ⊕ J)
  | inl a => if a = i then 2 else 0
  | inr j => if G.link i j then 1 else 0

theorem left_peak (i : I) : Peak (net G) (inl i) (profile G i) := by
  constructor
  · intro v
    cases v <;> simp only [profile, net] <;> split <;> omega
  · apply stable_iff.mpr
    refine ⟨?_, by simp⟩
    rintro _ _ _ ⟨a,j,rfl,rfl,rfl,link⟩ _
    by_cases h : a = i
    · subst a
      simp [profile, link]
    · simp [profile, h]
  · simp [profile, net]
  · intro q _ st full v
    cases v with
    | inl a =>
      by_cases h : a = i
      · subst a
        simp [profile, full, net]
      · simp [profile, h]
    | inr j =>
      by_cases h : G.link i j = true
      · have bound := (stable_iff.mp st).1 (inl i) (inr j) 1 ⟨i,j,rfl,rfl,rfl,h⟩
        simp only [profile, h, ↓reduceIte, net] at bound full ⊢
        omega
      · simp [profile, h]

variable {G} {e : (I ⊕ J) → Q (I ⊕ J)}

theorem cover_left (ep : ∀ v, Peak (net G) v (e v)) (S : List I) (a : I) :
    cover base e (S.map inl) (inl a) = if a ∈ S then 2 else 1 := by
  induction S with
  | nil => simp [cover, base]
  | cons i S ih =>
    have h := (ep (inl i)).unique (left_peak G i)
    simp only [List.map_cons, cover, join, h, profile, ih, List.mem_cons]
    by_cases ha : a = i
    · subst a
      by_cases hs : i ∈ S <;> simp [hs] <;> omega
    · simp [ha]

theorem cover_right (ep : ∀ v, Peak (net G) v (e v)) (S : List I) (j : J) :
    cover base e (S.map inl) (inr j) = if S.any (fun i => G.link i j) then 1 else 0 := by
  induction S with
  | nil => simp [cover, base]
  | cons i S ih =>
    have h := (ep (inl i)).unique (left_peak G i)
    simp only [List.map_cons, cover, join, h, profile, ih, List.any_cons]
    by_cases ha : G.link i j = true <;>
      by_cases hs : S.any (fun i => G.link i j) = true <;> simp [ha, hs]

section
omit [DecidableEq I] [DecidableEq J]

private theorem delta_mass {V : Type} (H : Net V) {x y : Q V} (h : Below x y) :
    mass H y - mass H x = mass H (fun v => y v - x v) := by
  apply (Nat.sub_eq_iff_eq_add (mass_mono H h)).mpr
  unfold mass
  induction H.nodes with
  | nil => rfl
  | cons i xs ih =>
    have := h i
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem split_mass (G : Graph I J) (q : Q (I ⊕ J)) :
    mass (net G) q = (G.left.map (fun i => q (inl i))).sum +
      (G.right.map (fun j => q (inr j))).sum := by
  have aux (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.add_assoc]
  simp [mass, net, aux, Function.comp_def]

private theorem indicator_sum {V : Type} (xs : List V) (p : V → Bool) :
    (xs.map fun i => if p i then 1 else 0).sum = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases hp : p i = true <;> simp [hp, ih, Nat.add_comm]

end

/-- Selection uses membership only. Even if S contains repetitions, the
left enumeration contributes once per selected source and the right
enumeration contributes once per element in the union of their sets. -/
theorem rank_coverage (ep : ∀ v, Peak (net G) v (e v)) (S : List I) :
    rank (net G) base e (S.map inl) = hits G.left S + (neighbors G S).length := by
  rw [rank, delta_mass _ (le_cover _ _ _), split_mass]
  congr 1
  · rw [hits, ← indicator_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [cover_left ep]
    by_cases h : i ∈ S <;> simp [base, h]
  · rw [neighbors, ← indicator_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    rw [cover_right ep]
    simp [base]

/-! ## Hall inequalities for extra requests -/

/-- One local request at every left vertex, plus the extra multiset D.
Their order in the list imposes no service order. -/
def demand (G : Graph I J) (D : List I) : List (I ⊕ J) :=
  (G.left ++ D).map inl

/-- An extra request consumes a distinct place among the selected
sources' neighbors. Multiplicities in D count, repetitions in S do not. -/
def Hall (G : Graph I J) (D : List I) : Prop :=
  ∀ S : List I, hits D S ≤ (neighbors G S).length

private theorem hits_left (D S : List I) :
    hits (D.map (inl (β := J))) (S.map inl) = hits D S := by
  induction D with
  | nil => rfl
  | cons i D ih =>
    rw [List.map_cons, hits_cons, hits_cons, ih]
    simp

/-- Select only the left vertices in U. Dropping its right vertices
does not change the demand count and can only decrease the rank. -/
private def project (G : Graph I J) (U : List (I ⊕ J)) :=
  G.left.filter fun i => U.any (fun v => decide (v = inl i))

private theorem project_mem (G : Graph I J) (i : I) (U : List (I ⊕ J)) :
    i ∈ project G U ↔ inl i ∈ U := by
  simp [project, G.leftAll, List.any_eq_true]

private theorem project_subset (G : Graph I J) (U : List (I ⊕ J)) :
    (project G U).map inl ⊆ U := by
  intro v h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact (project_mem G i U).mp hi

private theorem hits_project (G : Graph I J) (D : List I) (U : List (I ⊕ J)) :
    hits (D.map inl) U = hits D (project G U) := by
  induction D with
  | nil => rfl
  | cons i D ih =>
    rw [List.map_cons, hits_cons, hits_cons, ih]
    by_cases h : inl i ∈ U
    · rw [if_pos h, if_pos ((project_mem _ _ _).mpr h)]
    · rw [if_neg h, if_neg (mt (project_mem _ _ _).mp h)]

theorem feasible_iff_hall (ep : ∀ v, Peak (net G) v (e v)) (D : List I) :
    Feasible (rank (net G) base e) (demand G D) ↔ Hall G D := by
  constructor
  · intro feasible S
    have h := feasible (S.map inl)
    rw [demand, hits_left, hits_append, rank_coverage ep] at h
    exact Nat.le_of_add_le_add_left h
  · intro hall U
    apply Nat.le_trans _ (rank_mono _ _ _ (project_subset G U))
    rw [demand, hits_project G, hits_append, rank_coverage ep]
    exact Nat.add_le_add_left (hall _) _

/-- Hall's inequalities characterize existence of some legal interleaving
that admits the requested multiset. -/
theorem admission_iff_hall (G : Graph I J) (D : List I) :
    (∃ y js, Input (net G) base y js ∧ (demand G D).Perm js) ↔ Hall G D := by
  obtain ⟨_,ep⟩ := peak_family (net G)
  have bp := base_profile G
  exact (admission_iff ep bp.valid bp.stable.internal _).trans (feasible_iff_hall ep D)

/-- The same inequalities characterize an adaptive order that guarantees
admission against every legal relaxation after each single offer. -/
theorem robust_iff_hall (G : Graph I J) (D : List I) :
    CanServe (net G) base (demand G D) ↔ Hall G D := by
  obtain ⟨_,ep⟩ := peak_family (net G)
  have bp := base_profile G
  exact (robust_iff ep bp.valid bp.stable.internal _).trans (feasible_iff_hall ep D)

end Pressure.Bipartite
