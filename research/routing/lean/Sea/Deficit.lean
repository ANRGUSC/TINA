import Sea.Admission

/-!
Minimum refusals with a freely permutable demand multiset. Select a
feasible submultiset first. The order used to select that submultiset
need not be the order chosen by the adaptive admission controller.
-/

namespace Pressure

variable {V : Type} [DecidableEq V] {G : Net V} {x y : Q V}
  {e : V → Q V} {ds keep lose js : List V}

/-- A failed insertion identifies a tight set containing the new item.
The union of that witness and all previous witnesses is still tight.
A successful insertion avoids the old tight set, preserving the witness. -/
theorem feasible_split {f : List V → Nat} (norm : f [] = 0)
    (submod : ∀ A B, f (A ++ B) + f (A.filter fun i => decide (i ∈ B)) ≤ f A + f B)
    (ds : List V) :
    ∃ keep lose S : List V, ds.Perm (keep ++ lose) ∧ Feasible f keep ∧
      lose ⊆ S ∧ hits keep S = f S := by
  induction ds with
  | nil =>
    exact ⟨[], [], [], .refl _, fun _ => Nat.zero_le _, List.nil_subset _, norm.symm⟩
  | cons i ds ih =>
    obtain ⟨ks,ls,S,perm,ok,sub,tight⟩ := ih
    by_cases add : Feasible f (i :: ks)
    · refine ⟨i :: ks, ls, S, .cons i perm, add, sub, ?_⟩
      have bound := add S
      rw [hits_cons] at bound ⊢
      omega
    · unfold Feasible at add
      obtain ⟨U,bad⟩ := Classical.not_forall.mp add
      rw [hits_cons] at bad
      have old := ok U
      have member : i ∈ U := by
        by_cases mem : i ∈ U
        · exact mem
        · rw [if_neg mem] at bad
          omega
      rw [if_pos member] at bad
      have tightU : hits ks U = f U := by omega
      have union := (ok.tight_pair submod tight tightU).1
      exact ⟨ks, i :: ls, S ++ U, List.perm_cons_append_cons i perm, ok,
        List.cons_subset.mpr ⟨List.mem_append_right S member,
          fun _ h => List.mem_append_left U (sub h)⟩, union⟩

/-- A lower bound on refusals for every admitted submultiset. -/
theorem rejection_bound (ep : ∀ v, Peak G v (e v)) (vx : Below x G.cap)
    (sx : Stable G false x) (order : ds.Perm (keep ++ lose))
    (plan : CanServe G x keep) (S : List V) :
    hits ds S ≤ rank G x e S + lose.length := by
  rw [hits_perm order, hits_append]
  have accepted := (robust_iff ep vx sx keep).mp plan S
  exact Nat.add_le_add accepted (List.length_filter_le _ _)

/-- The minimum loss is attained, with a matching subset attaining the
largest positive-part demand deficit. Equality holds also at zero loss. -/
theorem minimum_rejection (ep : ∀ v, Peak G v (e v)) (vx : Below x G.cap)
    (sx : Stable G false x) (ds : List V) :
    ∃ keep lose S : List V, ds.Perm (keep ++ lose) ∧ CanServe G x keep ∧
      hits ds S = rank G x e S + lose.length ∧
      (∀ U, hits ds U - rank G x e U ≤ lose.length) ∧
      (∀ ks ls : List V, ds.Perm (ks ++ ls) → CanServe G x ks → lose.length ≤ ls.length) := by
  obtain ⟨ks,ls,S,order,ok,sub,tight⟩ := feasible_split
    (rank_empty G x e) (rank_submodular G x e) ds
  have plan := (robust_iff ep vx sx ks).mpr ok
  have allLost : hits ls S = ls.length := by
    unfold hits
    rw [List.filter_eq_self.mpr (fun _ h => decide_eq_true (sub h))]
  have cert : hits ds S = rank G x e S + ls.length := by
    rw [hits_perm order, hits_append, tight, allLost]
  refine ⟨ks,ls,S,order,plan,cert,?_,?_⟩
  · intro U
    have bound := rejection_bound ep vx sx order plan U
    omega
  · intro ks' ls' order' plan'
    have bound := rejection_bound ep vx sx order' plan' S
    omega

theorem rejection_iff (ep : ∀ v, Peak G v (e v)) (vx : Below x G.cap)
    (sx : Stable G false x) (ds : List V) (k : Nat) :
    (∃ keep lose : List V, ds.Perm (keep ++ lose) ∧ CanServe G x keep ∧ lose.length ≤ k) ↔
      ∀ S, hits ds S ≤ rank G x e S + k := by
  constructor
  · rintro ⟨ks,ls,order,plan,budget⟩ S
    have bound := rejection_bound ep vx sx order plan S
    omega
  · intro bound
    obtain ⟨ks,ls,S,order,plan,cert,_,_⟩ := minimum_rejection ep vx sx ds
    have le := bound S
    exact ⟨ks,ls,order,plan,by omega⟩

private theorem valid_endpoint (run : Input G x y js) (vx : Below x G.cap) :
    Below y G.cap := by
  induction run with
  | refl => exact vx
  | @add x y i is space _ ih =>
    apply ih
    intro j
    by_cases eq : j = i
    · subst j
      simpa [inc] using space
    · simpa [inc,eq] using vx j
  | move step _ ih => exact ih (step.upper (stable_cap G) vx)

/-- For any optimum, every discarded source is full after *any*
execution of the kept multiset. This applies even before final settling:
one free slot would permit an extra admission and contradict optimality. -/
theorem optimal_tail_full (ep : ∀ v, Peak G v (e v)) (vx : Below x G.cap)
    (sx : Stable G false x) (order : ds.Perm (keep ++ lose))
    (opt : ∀ ks ls : List V, ds.Perm (ks ++ ls) → CanServe G x ks → lose.length ≤ ls.length)
    (run : Input G x y js) (perm : keep.Perm js) :
    ∀ i ∈ lose, y i = G.cap i := by
  intro i mem
  rcases Nat.eq_or_lt_of_le (valid_endpoint run vx i) with full | space
  · exact full
  · have extended : Input G x (inc y i) (js ++ [i]) := run.append (.add space .refl)
    have plan : CanServe G x (js ++ [i]) :=
      (robust_iff ep vx sx _).mpr (extended.necessary ep vx sx (.refl _))
    have order' : ds.Perm ((js ++ [i]) ++ lose.erase i) := by
      rw [List.append_assoc, List.singleton_append]
      exact order.trans (perm.append (List.perm_cons_erase mem))
    have bound := opt _ _ order' plan
    rw [List.length_erase_of_mem mem] at bound
    have positive := List.length_pos_of_mem mem
    omega

/-- The controller can be realized with a stable final state. -/
theorem CanServe.realize_stable (plan : CanServe G x keep) (sx : Stable G false x) :
    ∃ y js, Input G x y js ∧ keep.Perm js ∧ Stable G false y := by
  induction plan with
  | done => exact ⟨_,_,.refl,.refl _,sx⟩
  | @choose x ds i mem _ exist _ ih =>
    obtain ⟨y,t⟩ := exist
    obtain ⟨z,js,run,p,st⟩ := ih y t t.rested
    exact ⟨z,i :: js,(Input.of_fill t.fill).append run,
      (List.perm_cons_erase mem).trans (.cons i p),st⟩

/-- All rejected units can be offered after the kept ones, in any
order, with the same stable state throughout the rejection suffix. -/
theorem optimal_tail_drop (ep : ∀ v, Peak G v (e v)) (vx : Below x G.cap)
    (sx : Stable G false x) (order : ds.Perm (keep ++ lose))
    (plan : CanServe G x keep)
    (opt : ∀ ks ls : List V, ds.Perm (ks ++ ls) → CanServe G x ks → lose.length ≤ ls.length) :
    ∃ y js, Input G x y js ∧ keep.Perm js ∧ Stable G false y ∧
      ∀ i ∈ lose, Burst G i y 1 y 0 := by
  obtain ⟨z,ks,run,perm,st⟩ := plan.realize_stable sx
  have full := optimal_tail_full ep vx sx order opt run perm
  exact ⟨z,ks,run,perm,st,fun i mem => ⟨.refl,st,Nat.zero_le _,.inr (full i mem)⟩⟩

end Pressure
