import Sea.Decision

/-!
# The price of delayed routing on a directed graph

Actions are *all* finite walks between two fixed vertices. Parallel arcs,
cycles and shared segments are allowed. A vertex or arc can carry a time
index if use times are part of the routing plan. Tolls in different worlds
or on different arcs need satisfy no independence assumptions.

One posterior shortest-path problem per transcript gives the minimum cost.
Pricing arcs by their excess over the world-specific distance inequality
instead gives the exact regret. The distance labels are constructed here,
including when vertices off the chosen route have no path to the target.
-/

namespace Routing.Decision

variable {V E W O Y : Type} {G : V → E → V → Prop} {s t : V}

inductive Walk (G : V → E → V → Prop) : V → V → Type where
  | stop (u : V) : Walk G u u
  | hop {u v t : V} (e : E) (edge : G u e v) (tail : Walk G v t) : Walk G u t

abbrev Price (V E : Type) := V → E → V → Nat

def length (f : Price V E) : {s t : V} → Walk G s t → Nat
  | _, _, .stop _ => 0
  | u, _, .hop (v := v) e _ q => f u e v + length f q

noncomputable def distance (G : V → E → V → Prop) (s t : V) [Nonempty (Walk G s t)]
    (f : Price V E) : Nat :=
  least (fun p : Walk G s t => length f p)

def travel (G : V → E → V → Prop) (s t : V) (C : W → Price V E) (w : W)
    (p : Walk G s t) : Nat :=
  length (C w) p

/-- Posterior numerator of one arc toll, conditioned on the joint transcript. -/
def Law.posterior [DecidableEq O] (P : Law W) (obs : W → O) (C : W → Price V E)
    (x : O) : Price V E :=
  fun u e v => (P.fiber obs x).total (fun w => C w u e v)

theorem Law.path_score [DecidableEq O] (P : Law W) (obs : W → O) (C : W → Price V E)
    (x : O) (p : Walk G s t) :
    P.score obs (travel G s t C) x p = length (P.posterior obs C x) p := by
  induction p with
  | stop =>
    exact ((P.fiber obs x).total_zero_iff _).mpr (fun _ _ => rfl)
  | @hop u v t e _ q ih =>
    simp only [score, travel, length, posterior] at ih ⊢
    rw [Law.total_add, ih]

/-- A feasible distance label can only decrease the estimate obtained by
taking one arc and using the downstream label. -/
def Dual (G : V → E → V → Prop) (t : V) (f : Price V E) (d : V → Nat) : Prop :=
  d t = 0 ∧ ∀ u e v, G u e v → d u ≤ f u e v + d v

def slack (f : Price V E) (d : V → Nat) : Price V E :=
  fun u e v => f u e v + d v - d u

def tight (f : Price V E) (d : V → Nat) : {s t : V} → Walk G s t → Prop
  | _, _, .stop _ => True
  | u, _, .hop (v := v) e _ q => d u = f u e v + d v ∧ tight f d q

theorem Dual.telescope {f : Price V E} {d : V → Nat} (h : Dual G t f d)
    (p : Walk G s t) : d s + length (slack f d) p = length f p := by
  induction p with
  | stop => simp [length, h.1]
  | @hop u v t e he q ih =>
    have hl := h.2 _ _ _ he
    have hi := ih h
    rw [length, length]
    change d u + (f u e v + d v - d u + length (slack f d) q) = _
    omega

theorem Dual.tight_iff {f : Price V E} {d : V → Nat} (h : Dual G t f d)
    (p : Walk G s t) : tight f d p ↔ length (slack f d) p = 0 := by
  induction p with
  | stop => simp [length, tight]
  | @hop u v t e he q ih =>
    have hl := h.2 _ _ _ he
    rw [tight, ih h, length, Nat.add_eq_zero_iff]
    unfold slack
    omega

/-- A tight walk and a feasible label certify optimality against every walk. -/
theorem Dual.certificate {f : Price V E} {d : V → Nat} (h : Dual G t f d)
    (p : Walk G s t) (hp : tight f d p) :
    length f p = d s ∧ ∀ q : Walk G s t, length f p ≤ length f q := by
  have he := h.telescope p
  rw [(h.tight_iff p).mp hp, Nat.add_zero] at he
  exact ⟨he.symm, fun q => by rw [← he, ← h.telescope q]; exact Nat.le_add_right _ _⟩

/-! ## Attained distance labels without a connectivity hypothesis -/

/-- The extra alternative of choosing no route costs the cap. -/
private def cappedCost (f : Price V E) (cap : Nat) : Option (Walk G s t) → Nat
  | none => cap
  | some p => length f p

private noncomputable def capped (G : V → E → V → Prop) (t : V)
    (f : Price V E) (cap : Nat) (u : V) : Nat :=
  least (cappedCost (G := G) (s := u) (t := t) f cap)

private theorem capped_dual (G : V → E → V → Prop) (t : V) (f : Price V E) (cap : Nat) :
    Dual G t f (capped G t f cap) := by
  constructor
  · exact Nat.eq_zero_of_le_zero (least_le (cappedCost (G := G) f cap) (some (.stop t)))
  · intro u e v he
    have eq : capped G t f cap v =
        cappedCost f cap (argmin (cappedCost (G := G) (s := v) (t := t) f cap)) := rfl
    rw [eq]
    cases argmin (cappedCost (G := G) (s := v) (t := t) f cap) with
    | none =>
      have h : capped G t f cap u ≤ cap := least_le _ none
      exact Nat.le_trans h (Nat.le_add_left _ _)
    | some p => exact least_le (cappedCost f cap) (some (.hop e he p))

variable [Nonempty (Walk G s t)]

/-- Clip every downstream distance at the optimum from the source.
This keeps labels finite at unreachable vertices. -/
noncomputable def potential (G : V → E → V → Prop) (s t : V) [Nonempty (Walk G s t)]
    (f : Price V E) : V → Nat :=
  capped G t f (distance G s t f)

theorem potential_dual (G : V → E → V → Prop) (s t : V) [Nonempty (Walk G s t)]
    (f : Price V E) : Dual G t f (potential G s t f) :=
  capped_dual G t f _

theorem potential_source (G : V → E → V → Prop) (s t : V) [Nonempty (Walk G s t)]
    (f : Price V E) : potential G s t f s = distance G s t f := by
  apply Nat.le_antisymm
  · exact least_le _ none
  · let F := cappedCost (G := G) (s := s) (t := t) f (distance G s t f)
    change distance G s t f ≤ F (argmin F)
    cases argmin F with
    | none => exact Nat.le_refl _
    | some p => exact least_le _ p

theorem shortest_iff_tight (f : Price V E) (p : Walk G s t) :
    (∀ q : Walk G s t, length f p ≤ length f q) ↔ tight f (potential G s t f) p := by
  let h := potential_dual G s t f
  rw [← least_iff (fun q : Walk G s t => length f q) p, h.tight_iff]
  have he := h.telescope p
  rw [potential_source] at he
  change length f p = distance G s t f ↔ _
  omega

/-- Every arc crossing the cut in the forward direction costs at least k. -/
def Cut (G : V → E → V → Prop) (s t : V) (f : Price V E) (k : Nat) : Prop :=
  ∃ side : V → Prop, side s ∧ ¬side t ∧
    ∀ u e v, G u e v → side u → ¬side v → k ≤ f u e v

omit [Nonempty (Walk G s t)] in
private theorem cut_walk {f : Price V E} {k : Nat} (h : Cut G s t f k)
    (p : Walk G s t) : k ≤ length f p := by
  obtain ⟨side, hs, ht, crossing⟩ := h
  induction p with
  | stop => exact (ht hs).elim
  | @hop u v t e he q ih =>
    rw [length]
    by_cases hv : side v
    · exact Nat.le_trans (ih hv ht) (Nat.le_add_left _ _)
    · exact Nat.le_trans (crossing _ _ _ he hs hv) (Nat.le_add_right _ _)

theorem Cut.bound {f : Price V E} {k : Nat} (h : Cut G s t f k) :
    k ≤ distance G s t f :=
  cut_walk h (argmin (fun p : Walk G s t => length f p))

/-- Positive distance is equivalent to a cut with no free crossing. -/
theorem positive_iff_cut (G : V → E → V → Prop) (s t : V) [Nonempty (Walk G s t)]
    (f : Price V E) : 0 < distance G s t f ↔ Cut G s t f 1 := by
  refine ⟨?_, fun h => h.bound⟩
  intro hp
  have hd := potential_dual G s t f
  refine ⟨fun u => 0 < potential G s t f u, by simpa only [potential_source] using hp, by simp [hd.1], ?_⟩
  intro u e v he hu hv
  have hl := hd.2 u e v he
  omega

/-- Worldwise toll in excess of the shortest-distance inequality. -/
noncomputable def reduced (G : V → E → V → Prop) (s t : V) [Nonempty (Walk G s t)]
    (C : W → Price V E) (w : W) : Price V E :=
  slack (C w) (potential G s t (C w))

theorem path_excess (G : V → E → V → Prop) (s t : V) [Nonempty (Walk G s t)]
    (C : W → Price V E) :
    excess (travel G s t C) = travel G s t (reduced G s t C) := by
  funext w p
  have he := (potential_dual G s t (C w)).telescope p
  rw [potential_source] at he
  change length (C w) p - distance G s t (C w) =
    length (slack (C w) (potential G s t (C w))) p
  omega

section Posterior

variable [DecidableEq O] (P : Law W) (obs : W → O) (G : V → E → V → Prop)
    (s t : V) [Nonempty (Walk G s t)] (C : W → Price V E)

/-- One shortest-path computation per distinct transcript. Division by the
class mass would multiply every candidate length by the same factor. -/
theorem Law.path_value :
    P.value obs (travel G s t C) =
      (P.classes obs).total (fun x => distance G s t (P.posterior obs C x)) := by
  have table : P.score obs (travel G s t C) = travel G s t (P.posterior obs C) :=
    funext (fun x => funext (P.path_score obs C x))
  rw [value, table]
  rfl

theorem Law.shortest_iff (π : O → Walk G s t) :
    P.risk obs (travel G s t C) π = P.value obs (travel G s t C) ↔
      ∀ x ∈ (P.classes obs).worlds, ∀ q : Walk G s t,
        length (P.posterior obs C x) (π x) ≤ length (P.posterior obs C x) q := by
  simp only [P.optimal_iff, P.path_score]

/-- The entire gap to the oracle is a sum of shortest distances with
posterior *slack* prices. Shared edges are priced at each actual traversal. -/
theorem Law.path_regret :
    P.value obs (travel G s t C) = P.oracle (travel G s t C) +
      (P.classes obs).total
        (fun x => distance G s t (P.posterior obs (reduced G s t C) x)) := by
  rw [P.regret, path_excess, P.path_value]

/-- One common walk must use only tight arcs in every positive world of
the class. Common optimal endpoints or first hops alone would not suffice. -/
theorem Law.common_walk_iff :
    P.value obs (travel G s t C) = P.oracle (travel G s t C) ↔
      ∀ x, ∃ p : Walk G s t, ∀ w, P.live w → obs w = x →
        tight (C w) (potential G s t (C w)) p := by
  simp only [P.oracle_tie_iff, travel, ← shortest_iff_tight]

/-- A single obstructed class certifies a quantitative lower bound on
regret for the entire problem. -/
theorem Law.cut_bound (x : O) (hx : x ∈ (P.classes obs).worlds) {k : Nat}
    (h : Cut G s t (P.posterior obs (reduced G s t C) x) k) :
    P.oracle (travel G s t C) + k ≤ P.value obs (travel G s t C) := by
  rw [P.path_regret]
  apply Nat.add_le_add_left
  apply Nat.le_trans h.bound
  have ht := (P.classes obs).term_le
    (fun y => distance G s t (P.posterior obs (reduced G s t C) y)) hx
  simpa only [classes, Nat.one_mul] using ht

/-- Conversely, positive regret always has a cut witness. The side of the
cut can depend on the class, and different worlds can charge different arcs. -/
theorem Law.strict_iff_cut :
    P.oracle (travel G s t C) < P.value obs (travel G s t C) ↔
      ∃ x ∈ (P.classes obs).worlds, Cut G s t (P.posterior obs (reduced G s t C) x) 1 := by
  constructor
  · intro h
    rw [P.path_regret] at h
    let f := fun x => distance G s t (P.posterior obs (reduced G s t C) x)
    have hn : (P.classes obs).total f ≠ 0 := by
      dsimp [f]
      omega
    rw [Ne, Law.total_zero_iff] at hn
    simp only [Classical.not_forall, Classical.not_imp, exists_prop] at hn
    obtain ⟨x, hx, hp⟩ := hn
    exact ⟨x, hx.1, (positive_iff_cut _ _ _ _).mp (Nat.pos_of_ne_zero hp)⟩
  · rintro ⟨x, hx, h⟩
    exact P.cut_bound obs G s t C x hx h

variable [DecidableEq Y] (rich : W → Y) (project : Y → O)
    (recover : ∀ w, P.live w → project (rich w) = obs w)

include recover

/-- Partial revelation replaces world tolls by finer conditional totals.
The coarse optimum ties precisely for a simultaneous shortest walk. -/
theorem Law.common_refined_walk_iff :
    P.value obs (travel G s t C) = P.value rich (travel G s t C) ↔
      ∀ x, ∃ p : Walk G s t, ∀ y ∈ (P.classes rich).worlds, project y = x →
        tight (P.posterior rich C y) (potential G s t (P.posterior rich C y)) p := by
  rw [P.refinement_tie_iff obs rich project recover]
  simp only [P.path_score, ← shortest_iff_tight]

/-- Exact gain from an improved observation, without assuming it tells
the entire state. Use weighted arc slacks of the finer posterior problems. -/
theorem Law.refined_path_regret :
    P.value obs (travel G s t C) = P.value rich (travel G s t C) +
      ((P.classes rich).classes project).total (fun x => distance G s t
        ((P.classes rich).posterior project (reduced G s t (P.posterior rich C)) x)) := by
  have table : P.score rich (travel G s t C) = travel G s t (P.posterior rich C) :=
    funext (fun y => funext (P.path_score rich C y))
  rw [P.refinement_gain obs rich project recover, table, path_excess,
    (P.classes rich).path_value]

end Posterior

end Routing.Decision
