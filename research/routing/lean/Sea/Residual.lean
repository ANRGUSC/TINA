import Sea.Geometry

/-!
Early refusals without time separation. The input records only admitted
offers and internal moves. The lost list supplies the multiplicities of
unadmitted offers. Neither the comparison nor the accounting identity
requires a stable endpoint or assumes why those offers were lost.
-/

namespace Pressure

variable {V : Type} [DecidableEq V] {G : Net V} {x y b : Q V} {e : V → Q V}
  {ds keep lost ks ls : List V} {i : V}

/-- Any internally stable lower bound persists through all admissions
and intermediate moves, even when successive offers are not separated. -/
theorem Input.stable_lower (p : Input G x y keep) (sb : Stable G false b)
    (lo : Below b x) : Below b y := by
  induction p with
  | refl => exact lo
  | add _ _ ih =>
    apply ih
    intro j
    have := lo j
    simp only [inc]
    split <;> omega
  | move t _ ih => exact ih (t.lower sb lo)

theorem Input.capacity (p : Input G x y keep) (vx : Below x G.cap) :
    Below y G.cap := by
  induction p with
  | refl => exact vx
  | @add x y i is room _ ih =>
    apply ih
    intro j
    by_cases same : j = i
    · subst j
      simpa [inc] using room
    · simpa [inc,same] using vx j
  | move t _ ih => exact ih (t.upper (stable_cap G) vx)

/-- A refusal at a settled full queue is permanent throughout any
subsequent closed history. Fullness at an unsettled queue need not be. -/
theorem Input.full_persists (p : Input G x y keep) (vx : Below x G.cap)
    (sx : Stable G false x) (full : x i = G.cap i) : y i = G.cap i :=
  Nat.le_antisymm (p.capacity vx i) (full ▸ p.stable_lower sx (.refl _) i)

omit [DecidableEq V] in
private theorem cover_join (xy : Below x y) (e : V → Q V) (S : List V) :
    cover y e S = join (cover x e S) y := by
  apply Below.antisymm
  · exact cover_le (fun _ => Nat.le_max_right _ _)
      (fun _ h => (member_le_cover x e h).trans (le_join _ _))
  · have high : Below (cover x e S) (cover y e S) :=
      cover_le (xy.trans (le_cover _ _ _)) (fun _ h => member_le_cover _ _ h)
    exact fun j => Nat.max_le.mpr ⟨high j,le_cover y e S j⟩

/-- At each queue, count the final occupancy in excess of the original
cover of S. These units account exactly for the part of the mass gain
that did not reduce the room available to sources in S. -/
theorem Input.residual_balance (p : Input G x y keep) (sx : Stable G false x)
    (e : V → Q V) (S : List V) :
    rank G x e S + mass G (fun v => y v - cover x e S v) =
      keep.length + rank G y e S := by
  have xy := p.stable_lower sx (.refl _)
  have changeMass : mass G (cover y e S) = mass G (cover x e S) +
      mass G (fun v => y v - cover x e S v) := by
    rw [cover_join xy]
    unfold mass join
    induction G.nodes with
    | nil => rfl
    | cons i nodes ih =>
      simp only [List.map_cons,List.sum_cons]
      omega
  have start := mass_mono G (le_cover x e S)
  have finish := mass_mono G (le_cover y e S)
  have gain := p.mass_eq
  unfold rank
  omega

/-- Each admission at S consumes a unit of its room. Other sources
can also consume this room, but no admission consumes more than one. -/
theorem Input.rank_consumed (p : Input G x y keep) (ep : ∀ v, Peak G v (e v))
    (vx : Below x G.cap) (sx : Stable G false x) (S : List V) :
    hits keep S + rank G y e S ≤ rank G x e S ∧
    rank G x e S ≤ keep.length + rank G y e S := by
  have growth := p.meet_mass (fun i => decide (i ∈ S)) (cover_stable ep sx S)
    (fun _ h => cover_full ep vx (of_decide_eq_true h))
  have same : meet x (cover x e S) = x :=
    funext fun i => Nat.min_eq_left (le_cover x e S i)
  rw [same] at growth
  have balance := p.residual_balance sx e S
  rw [← service_mass, service, residue] at balance
  have gain := p.mass_eq
  have bound := mass_mono G (meet_le y (cover x e S))
  unfold hits
  omega

/-- The competitor may reorder the original offers adaptively. Even
when refusals happened before settlement, rank at y corrects the
factor-two inequality. The excess over the initial cover strengthens it. -/
theorem Input.residual_refined (p : Input G x y keep) (ep : ∀ v, Peak G v (e v))
    (vx : Below x G.cap) (sx : Stable G false x) (split : ds.Perm (keep ++ lost))
    (order : ds.Perm (ks ++ ls)) (plan : CanServe G x ks) :
    ks.length + hits keep lost + mass G (fun v => y v - cover x e lost v) ≤
      2 * keep.length + rank G y e lost := by
  have bound := rejection_bound ep vx sx order plan lost
  have allLost : hits lost lost = lost.length := by
    unfold hits
    rw [List.filter_eq_self.mpr (fun _ h => decide_eq_true h)]
  rw [hits_perm split, hits_append, allLost] at bound
  have size := (split.symm.trans order).length_eq
  rw [List.length_append, List.length_append] at size
  have balance := p.residual_balance sx e lost
  omega

theorem Input.residual_bound (p : Input G x y keep) (ep : ∀ v, Peak G v (e v))
    (vx : Below x G.cap) (sx : Stable G false x) (split : ds.Perm (keep ++ lost))
    (order : ds.Perm (ks ++ ls)) (plan : CanServe G x ks) :
    ks.length + hits keep lost ≤ 2 * keep.length + rank G y e lost := by
  have strong := p.residual_refined ep vx sx split order plan
  omega

theorem rank_zero_iff_full (ep : ∀ v, Peak G v (e v)) (vx : Below x G.cap)
    (sx : Stable G false x) (S : List V) :
    rank G x e S = 0 ↔ ∀ i ∈ S, x i = G.cap i := by
  constructor
  · intro zero i mem
    have le := le_cover x e S
    have bound := mass_mono G le
    unfold rank at zero
    have eq := eq_of_mass G le (by omega)
    exact congrFun eq i |>.trans (cover_full ep vx mem)
  · intro full
    have eq := (le_cover x e S).antisymm (cover_least ep vx sx (.refl _) full)
    rw [rank,← eq,Nat.sub_self]

/-- A fixed list of fresh offers at the named sources, processed in
blocks. The support may be reused. This is not limited to retrying the
original discarded units once each. -/
def topUp (G : Net V) (x : Q V) (e : V → Q V) : List V → List V
  | [] => []
  | i :: S => topUp G x e S ++ List.replicate (room G (cover x e S) (e i)) i

theorem topUp_input (ep : ∀ v, Peak G v (e v)) (vx : Below x G.cap)
    (sx : Stable G false x) (S : List V) :
    Input G x (cover x e S) (topUp G x e S) ∧ topUp G x e S ⊆ S := by
  induction S with
  | nil => exact ⟨.refl,List.nil_subset _⟩
  | cons i S ih =>
    have v := cover_valid ep vx S
    have s := cover_stable ep sx S
    obtain ⟨z,a,burst⟩ := burst_exists G i _ v (room G (cover x e S) (e i))
    obtain ⟨count,endpt⟩ := (ep i).burst v s burst
    rw [Nat.min_self] at count
    have full := endpt.mpr (Nat.le_refl _)
    have p := Input.of_fill burst.fill
    rw [count,full] at p
    refine ⟨ih.1.append p,List.append_subset.mpr ⟨List.subset_cons_of_subset _ ih.2,?_⟩⟩
    intro j mem
    exact List.mem_cons.mpr (.inl (List.mem_replicate.mp mem).2)

/-- At a stable endpoint, the residual rank is attainable using only
the refused sources and bounds every further such input, including
inputs that end before settling. -/
theorem residual_room (ep : ∀ v, Peak G v (e v)) (vy : Below y G.cap)
    (sy : Stable G false y) (lost : List V) :
    let offers := topUp G y e lost
    offers ⊆ lost ∧ offers.length = rank G y e lost ∧
    Input G y (cover y e lost) offers ∧ CanServe G y offers ∧
    ∀ ⦃z js⦄, Input G y z js → js ⊆ lost → js.length ≤ rank G y e lost := by
  obtain ⟨p,sub⟩ := topUp_input ep vy sy lost
  have plan := enough ep vy sy (p.necessary ep vy sy (.refl _))
  refine ⟨sub,?_,p,plan,?_⟩
  · rw [rank,p.mass_eq,Nat.add_sub_cancel_left]
  · intro z js run support
    have bound := run.necessary ep vy sy (.refl _) lost
    unfold hits at bound
    rwa [List.filter_eq_self.mpr (fun _ h => decide_eq_true (support h))] at bound

/-- If each refused unit can be retried only once, replace the
unlimited-support correction by the exact maximum retry count. In
this inequality the other terms use a worst subset S for
the finite retry instance, which need not include every lost source. -/
theorem Input.residual_finite (p : Input G x y keep) (ep : ∀ v, Peak G v (e v))
    (vx : Below x G.cap) (sx : Stable G false x) (sy : Stable G false y)
    (split : ds.Perm (keep ++ lost)) :
    ∃ retry skipped S : List V, lost.Perm (retry ++ skipped) ∧ CanServe G y retry ∧
      hits lost S = rank G y e S + skipped.length ∧
      (∀ rs drops : List V, lost.Perm (rs ++ drops) → CanServe G y rs →
        rs.length ≤ retry.length) ∧
      ∀ ⦃kept dropped : List V⦄, ds.Perm (kept ++ dropped) → CanServe G x kept →
        kept.length + hits keep S + mass G (fun v => y v - cover x e S v) ≤
          2 * keep.length + retry.length := by
  obtain ⟨retry,skipped,S,perm,plan,cert,_,opt⟩ :=
    minimum_rejection ep (p.capacity vx) sy lost
  have size := perm.length_eq
  rw [List.length_append] at size
  refine ⟨retry,skipped,S,perm,plan,cert,?_,?_⟩
  · intro rs drops order possible
    have best := opt rs drops order possible
    have total := order.length_eq
    rw [List.length_append] at total
    omega
  · intro kept dropped order possible
    have total := (split.symm.trans order).length_eq
    rw [List.length_append,List.length_append] at total
    have bound := rejection_bound ep vx sx order possible S
    rw [hits_perm split,hits_append,cert] at bound
    have balance := p.residual_balance sx e S
    omega

end Pressure
