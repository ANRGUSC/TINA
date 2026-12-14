import Std

/-!
A demand list records multiplicity. A list used to select demands acts as
a set, so duplicates in a selector have no effect. The argument requires
neither a finite ground type nor an enumeration of its subsets.
-/

namespace Pressure

variable {V : Type} [DecidableEq V]

def hits (ds S : List V) : Nat := (ds.filter fun i => decide (i ∈ S)).length

def Feasible (f : List V → Nat) (ds : List V) : Prop := ∀ S, hits ds S ≤ f S

theorem hits_cons (i : V) (ds S : List V) :
    hits (i :: ds) S = hits ds S + if i ∈ S then 1 else 0 := by
  by_cases hi : i ∈ S <;> simp [hits, hi]

theorem hits_append (xs ys S : List V) :
    hits (xs ++ ys) S = hits xs S + hits ys S := by
  simp [hits]

theorem hits_mono (ds : List V) {S T : List V} (sub : S ⊆ T) :
    hits ds S ≤ hits ds T := by
  induction ds with
  | nil => exact Nat.le_refl _
  | cons i ds ih =>
    rw [hits_cons, hits_cons]
    by_cases hi : i ∈ S
    · rw [if_pos hi, if_pos (sub hi)]
      omega
    · rw [if_neg hi]
      omega

theorem hits_strict {ds S T : List V} {i : V} (sub : S ⊆ T)
    (demanded : i ∈ ds) (inside : i ∈ T) (outside : i ∉ S) :
    hits ds S < hits ds T := by
  obtain ⟨xs, ys, rfl⟩ := List.mem_iff_append.mp demanded
  rw [hits_append, hits_append, hits_cons, hits_cons, if_neg outside, if_pos inside]
  have prefixLe := hits_mono xs sub
  have suffixLe := hits_mono ys sub
  omega

theorem hits_modular (ds A B : List V) :
    hits ds (A ++ B) + hits ds (A.filter fun i => decide (i ∈ B)) =
      hits ds A + hits ds B := by
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    rw [hits_cons, hits_cons, hits_cons, hits_cons]
    by_cases ai : i ∈ A <;> by_cases bi : i ∈ B <;>
      simp [ai, bi] <;> omega

variable {f : List V → Nat} {ds : List V}

/-- Tightness is closed under intersection and union. The submodular
inequality is an equality on any pair of tight selectors. -/
theorem Feasible.tight_pair (ok : Feasible f ds)
    (submod : ∀ A B, f (A ++ B) + f (A.filter fun i => decide (i ∈ B)) ≤ f A + f B)
    {A B : List V} (a : hits ds A = f A) (b : hits ds B = f B) :
    hits ds (A ++ B) = f (A ++ B) ∧
    hits ds (A.filter fun i => decide (i ∈ B)) = f (A.filter fun i => decide (i ∈ B)) ∧
    f (A ++ B) + f (A.filter fun i => decide (i ∈ B)) = f A + f B := by
  have modular := hits_modular ds A B
  have sub := submod A B
  have unionLe := ok (A ++ B)
  have interLe := ok (A.filter fun i => decide (i ∈ B))
  omega

private theorem minimum_tight (T : List V) (positive : 0 < hits ds T)
    (tight : hits ds T = f T) :
    ∃ S, 0 < hits ds S ∧ hits ds S = f S ∧
      ∀ U, 0 < hits ds U → hits ds U = f U → hits ds S ≤ hits ds U := by
  by_cases smaller : ∃ A, 0 < hits ds A ∧ hits ds A = f A ∧ hits ds A < hits ds T
  · obtain ⟨A,pos,eq,lt⟩ := smaller
    exact minimum_tight A pos eq
  · refine ⟨T, positive, tight, ?_⟩
    intro U pos eq
    exact Nat.le_of_not_gt fun lt => smaller ⟨U,pos,eq,lt⟩
termination_by hits ds T

/-- Select an actual demand whose full singleton value is available
above every tight selector omitting it. -/
theorem tight_selector (norm : f [] = 0) (mono : ∀ {A B : List V}, A ⊆ B → f A ≤ f B)
    (submod : ∀ A B, f (A ++ B) + f (A.filter fun i => decide (i ∈ B)) ≤ f A + f B)
    (ok : Feasible f ds) (ne : ds ≠ []) :
    ∃ i ∈ ds, ∀ U : List V, i ∉ U → hits ds U = f U → f (i :: U) = f U + f [i] := by
  have upper (i : V) (U : List V) (away : i ∉ U) : f (i :: U) ≤ f U + f [i] := by
    simpa [away, norm, Nat.add_comm] using submod [i] U
  by_cases somePos : ∃ A, 0 < hits ds A ∧ hits ds A = f A
  · obtain ⟨A,pos,eq⟩ := somePos
    obtain ⟨T,positive,tight,least⟩ := minimum_tight A pos eq
    obtain ⟨i,demanded,member⟩ := List.length_filter_pos_iff.mp positive
    have inside : i ∈ T := of_decide_eq_true member
    refine ⟨i, demanded, ?_⟩
    intro U away u
    obtain ⟨_,inter,exactSum⟩ := ok.tight_pair submod tight u
    let I := T.filter fun j => decide (j ∈ U)
    have sub : I ⊆ T := fun _ h => (List.mem_filter.mp h).1
    have outside : i ∉ I := by simp [I, away]
    have strict := hits_strict sub demanded inside outside
    have zero : f I = 0 := by
      have no : ¬ 0 < hits ds I := fun p => Nat.not_le_of_lt strict (least I p inter)
      change hits ds I = f I at inter
      omega
    have larger : f (T ++ U) ≤ f ((i :: U) ++ T) := by
      apply mono
      intro j h
      simp only [List.mem_append, List.mem_cons] at h ⊢
      exact h.elim Or.inr (fun hu => .inl (.inr hu))
    have smaller : f [i] ≤ f ((i :: U).filter fun j => decide (j ∈ T)) := by
      apply mono
      simp [inside]
    have cut := submod (i :: U) T
    have bound := upper i U away
    change f (T ++ U) + f I = f T + f U at exactSum
    omega
  · obtain ⟨i,demanded⟩ := List.exists_mem_of_ne_nil ds ne
    refine ⟨i, demanded, ?_⟩
    intro U away u
    have no : ¬ 0 < hits ds U := fun p => somePos ⟨U,p,u⟩
    have low : f [i] ≤ f (i :: U) := mono (by simp)
    have bound := upper i U away
    omega

end Pressure
