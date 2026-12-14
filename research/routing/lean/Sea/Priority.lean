import Sea.Deficit
import Sea.Greedy

/-!
Finite demand with nonnegative integer values. Greedily *select* demands
in descending order of value by testing feasibility after each insertion.
This is an offline submultiset choice. The controller may later admit the
chosen demands in a different order, adapting to the observed relaxations.
-/

namespace Pressure

variable {V : Type} [DecidableEq V] {f : List V → Nat}
  {ds ks ls js rest : List V} {G : Net V} {x : Q V} {e : V → Q V}

/-- Every skipped demand belongs to one set saturated by the kept demands. -/
private def Covered (f : List V → Nat) (ks ls : List V) : Prop :=
  ∃ S : List V, ls ⊆ S ∧ hits ks S = f S

private theorem insert_demand
    (submod : ∀ A B, f (A ++ B) + f (A.filter fun i => decide (i ∈ B)) ≤ f A + f B)
    (ok : Feasible f ks) (cert : Covered f ks ls) (i : V) :
    ∃ keep lose : List V, (i :: (ks ++ ls)).Perm (keep ++ lose) ∧
      Feasible f keep ∧ Covered f keep lose ∧
      ∀ p : V → Bool, p i = false →
        keep.filter p = ks.filter p ∧ lose.filter p = ls.filter p := by
  obtain ⟨S,sub,tight⟩ := cert
  by_cases add : Feasible f (i :: ks)
  · refine ⟨i :: ks,ls,.refl _,add,⟨S,sub,?_⟩,?_⟩
    · have bound := add S
      rw [hits_cons] at bound ⊢
      omega
    · intro p no
      simp [no]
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
    refine ⟨ks,i :: ls,List.perm_middle.symm,ok,⟨S ++ U,?_,union⟩,?_⟩
    · exact List.cons_subset.mpr ⟨List.mem_append_right S member,
        fun _ h => List.mem_append_left U (sub h)⟩
    · intro p no
      simp [no]

/-- The input is ascending, so processing the tail first examines the
largest values first. A new item either lies below a given threshold
or makes the entire processed multiset count towards that threshold. -/
private theorem sorted_selection (norm : f [] = 0)
    (submod : ∀ A B, f (A ++ B) + f (A.filter fun i => decide (i ∈ B)) ≤ f A + f B)
    (w : Q V) (sorted : ds.Pairwise fun i j => w i ≤ w j) :
    ∃ keep lose : List V, ds.Perm (keep ++ lose) ∧ Feasible f keep ∧
      Covered f keep lose ∧ ∀ t, Covered f (keep.filter (above w t)) (lose.filter (above w t)) := by
  induction ds with
  | nil =>
    have empty : Covered f [] [] := ⟨[], List.nil_subset _, norm.symm⟩
    exact ⟨[], [], .refl _, fun _ => Nat.zero_le _, empty, fun _ => empty⟩
  | cons i ds ih =>
    obtain ⟨low,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨ks,ls,perm,ok,cert,layers⟩ := ih tail
    obtain ⟨keep,lose,perm',ok',cert',same⟩ := insert_demand submod ok cert i
    have order := (perm.cons i).trans perm'
    refine ⟨keep,lose,order,ok',cert',?_⟩
    intro t
    by_cases high : t < w i
    · have all (j : V) (mem : j ∈ keep ++ lose) : above w t j = true := by
        apply decide_eq_true
        rcases List.mem_cons.mp (order.mem_iff.mpr mem) with eq | inTail
        · exact eq.symm ▸ high
        · exact Nat.lt_of_lt_of_le high (low j inTail)
      have left : keep.filter (above w t) = keep :=
        List.filter_eq_self.mpr fun j mem => all j (List.mem_append_left _ mem)
      have right : lose.filter (above w t) = lose :=
        List.filter_eq_self.mpr fun j mem => all j (List.mem_append_right _ mem)
      rw [left,right]
      exact cert'
    · obtain ⟨left,right⟩ := same (above w t) (by simp [above,high])
      rw [left,right]
      exact layers t

private theorem weighted_selection (norm : f [] = 0)
    (submod : ∀ A B, f (A ++ B) + f (A.filter fun i => decide (i ∈ B)) ≤ f A + f B)
    (ds : List V) (w : Q V) :
    ∃ keep lose : List V, ds.Perm (keep ++ lose) ∧ Feasible f keep ∧
      Covered f keep lose ∧ ∀ t, Covered f (keep.filter (above w t)) (lose.filter (above w t)) := by
  let le := fun i j => decide (w i ≤ w j)
  have tr : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le,decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have total : ∀ a b, (le a b || le b a) = true := by
    intro a b
    simp [le,Nat.le_total]
  have sorted : (ds.mergeSort le).Pairwise (fun i j => w i ≤ w j) := by
    simpa only [le,decide_eq_true_eq] using List.sorted_mergeSort tr total ds
  obtain ⟨ks,ls,perm,cert⟩ := sorted_selection norm submod w sorted
  exact ⟨ks,ls,(List.mergeSort_perm ds le).symm.trans perm,cert⟩

omit [DecidableEq V] in
private theorem filter_order (order : ds.Perm (ks ++ ls)) (p : V → Bool) :
    (ds.filter p).Perm (ks.filter p ++ ls.filter p) := by
  simpa only [List.filter_append] using order.filter p

private theorem filter_feasible (ok : Feasible f js) (p : V → Bool) :
    Feasible f (js.filter p) := by
  intro S
  have sub : (js.filter p).Sublist js := List.filter_sublist
  exact Nat.le_trans (sub.filter (fun i => decide (i ∈ S))).length_le (ok S)

private theorem covered_witness (order : ds.Perm (ks ++ ls)) (cert : Covered f ks ls) :
    ∃ S, hits ds S = f S + ls.length := by
  obtain ⟨S,sub,tight⟩ := cert
  have allLost : hits ls S = ls.length := by
    unfold hits
    rw [List.filter_eq_self.mpr (fun _ h => decide_eq_true (sub h))]
  exact ⟨S,by rw [hits_perm order,hits_append,tight,allLost]⟩

private theorem covered_max (order : ds.Perm (ks ++ ls)) (cert : Covered f ks ls)
    (other : ds.Perm (js ++ rest)) (ok : Feasible f js) :
    js.length ≤ ks.length := by
  obtain ⟨S,tight⟩ := covered_witness order cert
  have bound : hits ds S ≤ f S + rest.length := by
    rw [hits_perm other,hits_append]
    exact Nat.add_le_add (ok S) (List.length_filter_le _ _)
  have total := order.length_eq
  have total' := other.length_eq
  rw [List.length_append] at total total'
  omega

omit [DecidableEq V] in
/-- Pointwise comparison of threshold counts implies comparison of
total admitted values, counting each occurrence of each demand. -/
theorem threshold_value_le (G : Net V) (w : Q V)
    (layers : ∀ t, (js.filter (above w t)).length ≤ (ks.filter (above w t)).length) :
    (js.map w).sum ≤ (ks.map w).sum := by
  have cap (i : V) : w i ≤ mass G w := by
    suffices ∀ vs : List V, i ∈ vs → w i ≤ (vs.map w).sum from this G.nodes (G.complete i)
    intro vs mem
    induction vs with
    | nil => simp at mem
    | cons j nodes ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp mem with eq | inside
      · subst j
        exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih inside) (Nat.le_add_left _ _)
  rw [weight_layers w js _ cap, weight_layers w ks _ cap]
  induction List.range (mass G w) with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (layers t) ih

/-- One robustly servable selection admits the maximum possible total
number of demands. For every value threshold, its rejected demands
above that threshold also have an exact subset-deficit certificate. -/
theorem finite_priority_certificates (ep : ∀ v, Peak G v (e v)) (vx : Below x G.cap)
    (sx : Stable G false x) (ds : List V) (w : Q V) :
    ∃ keep lose : List V, ds.Perm (keep ++ lose) ∧ CanServe G x keep ∧
      (∃ S, hits ds S = rank G x e S + lose.length) ∧
      (∀ t, ∃ S, hits (ds.filter (above w t)) S =
        rank G x e S + (lose.filter (above w t)).length) := by
  obtain ⟨keep,lose,order,ok,cert,layers⟩ :=
    weighted_selection (rank_empty G x e) (rank_submodular G x e) ds w
  exact ⟨keep,lose,order,enough ep vx sx ok,covered_witness order cert,
    fun t => covered_witness (filter_order order _) (layers t)⟩

/-- The competitors can use any order, interleave moves with admissions
and end before settling. The winning demand multiset has a controller
robust to every relaxation, and it attains all threshold maxima at once. -/
theorem finite_priority (ep : ∀ v, Peak G v (e v)) (vx : Below x G.cap)
    (sx : Stable G false x) (ds : List V) (w : Q V) :
    ∃ keep lose : List V, ds.Perm (keep ++ lose) ∧ CanServe G x keep ∧
      ∀ ⦃y js rest⦄, Input G x y js → ds.Perm (js ++ rest) →
        js.length ≤ keep.length ∧
        (∀ t, (js.filter (above w t)).length ≤ (keep.filter (above w t)).length) ∧
        (js.map w).sum ≤ (keep.map w).sum := by
  obtain ⟨keep,lose,order,ok,cert,layers⟩ :=
    weighted_selection (rank_empty G x e) (rank_submodular G x e) ds w
  refine ⟨keep,lose,order,enough ep vx sx ok,?_⟩
  intro y offered dropped run perm
  have other := run.necessary ep vx sx (.refl _)
  have counts (t : Nat) :
      (offered.filter (above w t)).length ≤ (keep.filter (above w t)).length :=
    covered_max (filter_order order _) (layers t) (filter_order perm _) (filter_feasible other _)
  exact ⟨covered_max order cert perm other,counts,threshold_value_le G w counts⟩

/-- A stable execution of the optimal multiset, with all discarded
units offerable at full sources after the accepted list. Its accepted
multiset is also robustly servable under other relaxation choices. -/
theorem finite_priority_realized (ep : ∀ v, Peak G v (e v)) (vx : Below x G.cap)
    (sx : Stable G false x) (ds : List V) (w : Q V) :
    ∃ y keep lose, ds.Perm (keep ++ lose) ∧ Input G x y keep ∧ CanServe G x keep ∧
      Stable G false y ∧ (∀ i ∈ lose, Burst G i y 1 y 0) ∧
      ∀ ⦃z js rest⦄, Input G x z js → ds.Perm (js ++ rest) →
        js.length ≤ keep.length ∧
        (∀ t, (js.filter (above w t)).length ≤ (keep.filter (above w t)).length) ∧
        (js.map w).sum ≤ (keep.map w).sum := by
  obtain ⟨ks,ls,order,plan,best⟩ := finite_priority ep vx sx ds w
  have opt (other rest : List V) (perm : ds.Perm (other ++ rest)) (p : CanServe G x other) :
      ls.length ≤ rest.length := by
    obtain ⟨z,js,run,seq⟩ := p.realize
    have le := (best run (perm.trans (seq.append (.refl _)))).1
    have a := order.length_eq
    have b := perm.length_eq
    have c := seq.length_eq
    rw [List.length_append] at a b
    omega
  obtain ⟨y,keep,run,perm,st,tail⟩ := optimal_tail_drop ep vx sx order plan opt
  have robust := enough ep vx sx (run.necessary ep vx sx (.refl _))
  refine ⟨y,keep,ls,order.trans (perm.append (.refl _)),run,robust,st,tail,?_⟩
  intro z other rest p split
  obtain ⟨size,counts,_⟩ := best p split
  have layers (t : Nat) :
      (other.filter (above w t)).length ≤ (keep.filter (above w t)).length :=
    Nat.le_trans (counts t) (Nat.le_of_eq (perm.filter _).length_eq)
  exact ⟨Nat.le_trans size (Nat.le_of_eq perm.length_eq),layers,threshold_value_le G w layers⟩

end Pressure
