import Sea.Rank
import Sea.Subset
import Sea.Tight

/-! Exact finite admission region. The demand list is a multiset,
not a required order. The next choice may depend on the actual
occupancies left by the previous relaxation. -/
namespace Pressure

variable {V : Type} [DecidableEq V] {G : Net V} {x y z : Q V}
  {e : V → Q V} {ds js U : List V} {i : V}

theorem hits_perm (p : ds.Perm js) (S : List V) : hits ds S = hits js S :=
  (p.filter (fun i => decide (i ∈ S))).length_eq

theorem Input.necessary (p : Input G x y js) (ep : ∀ v, Peak G v (e v))
    (vx : Below x G.cap) (sx : Stable G false x) (order : ds.Perm js) :
    Feasible (rank G x e) ds := by
  intro S
  rw [hits_perm order]
  exact p.subset_bound (fun i => decide (i ∈ S)) (le_cover x e S)
    (cover_valid ep vx S) (cover_stable ep sx S)
    (fun _ h => cover_full ep vx (of_decide_eq_true h))

/-- One accepted addition can use up at most one place of any
group's residual rank, even if it moves deep into the graph. -/
theorem rank_after_unit (sx : Stable G false x) (p : Fill G i x y 1)
    (e : V → Q V) (S : List V) :
    rank G x e S ≤ rank G y e S + 1 := by
  have xy := p.lower sx (.refl _)
  have xy' : Below (cover x e S) (cover y e S) :=
    cover_le (xy.trans (le_cover _ _ _)) (fun _ hi => member_le_cover _ _ hi)
  have diff := p.mass_eq
  have cmp := mass_mono G xy'
  unfold rank
  omega

/-- Groups containing the chosen source lose exactly one place. -/
theorem rank_spent (ep : ∀ v, Peak G v (e v)) (vx : Below x G.cap)
    (sx : Stable G false x) (p : Fill G i x y 1) (mem : i ∈ U) :
    rank G x e U = rank G y e U + 1 := by
  have upper := p.upper (cover_stable ep sx U) (cover_full ep vx mem) (le_cover x e U)
  have cov : Below (cover y e U) (cover x e U) :=
    cover_le upper (fun _ hi => member_le_cover _ _ hi)
  have low := rank_after_unit sx p e U
  have cmp := mass_mono G cov
  have high := mass_mono G upper
  have diff := p.mass_eq
  unfold rank at *
  omega

/-- If the chosen singleton's rank adds without overlap to a group,
then every resulting relaxation preserves that group's rank. -/
theorem rank_protected (ep : ∀ v, Peak G v (e v)) (vx : Below x G.cap)
    (sx : Stable G false x) (p : Fill G i x y 1)
    (separate : rank G x e (i::U) = rank G x e U + rank G x e [i]) :
    rank G x e U ≤ rank G y e U := by
  have one := rank_spent ep vx sx p (show i ∈ [i] by simp)
  have both := rank_spent ep vx sx p (show i ∈ i :: U from List.mem_cons_self)
  have sub := rank_submodular G y e [i] U
  rw [List.singleton_append] at sub
  omega

theorem safe_next (ep : ∀ v, Peak G v (e v)) (vx : Below x G.cap)
    (sx : Stable G false x) (ok : Feasible (rank G x e) ds) (ne : ds ≠ []) :
    ∃ i ∈ ds, x i < G.cap i ∧ ∀ y, Burst G i x 1 y 1 →
      Feasible (rank G y e) (ds.erase i) := by
  obtain ⟨i,mem,protect⟩ := tight_selector (rank_empty G x e)
    (fun h => rank_mono G x e h) (rank_submodular G x e) ok ne
  have count (S : List V) : hits ds S = hits (ds.erase i) S + if i ∈ S then 1 else 0 :=
    (hits_perm (List.perm_cons_erase mem) S).trans (hits_cons ..)
  have room : x i < G.cap i := by
    have pos := ok [i]
    rw [count,if_pos (show i ∈ [i] by simp)] at pos
    apply (rank_gain_pos ep vx sx [] i).mp
    rw [List.nil_append,rank_empty]
    omega
  refine ⟨i,mem,room,?_⟩
  intro y t S
  have le := ok S
  have bound := rank_after_unit sx t.fill e S
  have eq := count S
  by_cases inside : i ∈ S
  · rw [if_pos inside] at eq
    omega
  · rw [if_neg inside] at eq
    rcases Nat.eq_or_lt_of_le le with tight | slack
    · have saved := rank_protected ep vx sx t.fill (protect S inside tight)
      omega
    · omega

/-- Existence of an adaptive controller that wins against every legal
choice of internal moves. Establishing room also rules out vacuity. -/
inductive CanServe (G : Net V) : Q V → List V → Prop
| done {x} : CanServe G x []
| choose {x ds i} (mem : i ∈ ds) (space : x i < G.cap i)
    (possible : ∃ y, Burst G i x 1 y 1)
    (every : ∀ y, Burst G i x 1 y 1 → CanServe G y (ds.erase i)) :
    CanServe G x ds

theorem enough {x : Q V} {ds : List V} (ep : ∀ v, Peak G v (e v)) (vx : Below x G.cap)
    (sx : Stable G false x) (ok : Feasible (rank G x e) ds) : CanServe G x ds := by
  by_cases ne : ds = []
  · subst ds; exact .done
  obtain ⟨i,mem,space,rest⟩ := safe_next ep vx sx ok ne
  refine .choose mem space ?_ ?_
  · obtain ⟨y,n,t,st⟩ := settle_exists G false (inc x i)
    exact ⟨y,.add space (t.concat_fill .refl),st,Nat.le_refl _,.inl rfl⟩
  · intro y t
    exact enough ep (t.fill.valid vx) t.rested (rest y t)
termination_by ds.length
decreasing_by
  rw [List.length_erase_of_mem mem]
  have pos : 0 < ds.length := by
    cases ds with
    | nil => exact (ne rfl).elim
    | cons => exact Nat.succ_pos _
  omega

theorem CanServe.realize (plan : CanServe G x ds) :
    ∃ y js, Input G x y js ∧ ds.Perm js := by
  induction plan with
  | done => exact ⟨_,_,.refl,.refl _⟩
  | @choose x ds i mem _ exist _ ih =>
    obtain ⟨y,t⟩ := exist
    obtain ⟨z,js,run,p⟩ := ih y t
    exact ⟨z,i :: js,(Input.of_fill t.fill).append run,
      (List.perm_cons_erase mem).trans (.cons i p)⟩

theorem admission_iff (ep : ∀ v, Peak G v (e v)) (vx : Below x G.cap)
    (sx : Stable G false x) (ds : List V) :
    (∃ y js, Input G x y js ∧ ds.Perm js) ↔ Feasible (rank G x e) ds :=
  ⟨fun ⟨_,_,p,order⟩ => p.necessary ep vx sx order,
    fun ok => (enough ep vx sx ok).realize⟩

theorem robust_iff (ep : ∀ v, Peak G v (e v)) (vx : Below x G.cap)
    (sx : Stable G false x) (ds : List V) :
    CanServe G x ds ↔ Feasible (rank G x e) ds :=
  ⟨fun h => (admission_iff ep vx sx ds).mp h.realize, enough ep vx sx⟩

end Pressure
