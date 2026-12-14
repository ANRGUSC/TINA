import Sea.Monotone

/-!
# Uniform buffers and ordinary directed distances

The walk costs here ignore capacities. A missing minimum means there is
no walk. With a common capacity, the two distances through each vertex
determine its service contribution and the exact effect of one extra
slot at every queue.
-/
namespace Pressure

variable {V : Type} {G : Net V} {s v : V} {a d C : Nat} {e b f c : Q V}

/-- All ordinary forward costs, including the empty walk at the source. -/
inductive SourceCost (edge : V → V → Nat → Prop) (s : V) : V → Nat → Prop
| start : SourceCost edge s s 0
| hop {u v d h} (prior : SourceCost edge s u d) (link : edge u v h) :
    SourceCost edge s v (d + h)

/-- Costs of walks to an exit, including the final exit penalty. -/
inductive OutletCost (edge : V → V → Nat → Prop) (outlet : V → Nat → Prop) :
    V → Nat → Prop
| exit {u h} (port : outlet u h) : OutletCost edge outlet u h
| hop {u v d h} (link : edge u v h) (tail : OutletCost edge outlet v d) :
    OutletCost edge outlet u (d + h)

/-- A minimum carries both an attaining walk and the lower bound. -/
def LeastCost (P : Nat → Prop) : Option Nat → Prop
| none => ∀ n, ¬ P n
| some d => P d ∧ ∀ n, P n → d ≤ n

theorem leastCost_exists (P : Nat → Prop) : ∃ z, LeastCost P z := by
  by_cases reached : ∃ n, P n
  · obtain ⟨n, possible⟩ := reached
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases lower : ∃ k, k < n ∧ P k
      · obtain ⟨k, lt, ok⟩ := lower
        exact ih k lt ok
      · exact ⟨some n, possible, fun k ok => Nat.le_of_not_lt fun lt => lower ⟨k, lt, ok⟩⟩
  · exact ⟨none, fun n ok => reached ⟨n, ok⟩⟩

noncomputable def shortestCost (P : Nat → Prop) : Option Nat :=
  Classical.choose (leastCost_exists P)

theorem shortestCost_spec (P : Nat → Prop) : LeastCost P (shortestCost P) :=
  Classical.choose_spec (leastCost_exists P)

theorem shortestCost_none (P : Nat → Prop) :
    shortestCost P = none ↔ ¬ ∃ n, P n := by
  have spec := shortestCost_spec P
  cases h : shortestCost P with
  | none =>
    rw [h] at spec
    exact ⟨fun _ ⟨n, ok⟩ => spec n ok, fun _ => rfl⟩
  | some n =>
    rw [h] at spec
    exact ⟨by simp, fun absent => (absent ⟨n, spec.1⟩).elim⟩

theorem shortestCost_le {P : Nat → Prop} (ok : P d) (fallback : Nat) :
    (shortestCost P).getD fallback ≤ d := by
  have spec := shortestCost_spec P
  cases h : shortestCost P with
  | none => exact ((shortestCost_none P).mp h ⟨d, ok⟩).elim
  | some n =>
    rw [h] at spec
    exact spec.2 d ok

theorem shortestCost_attains (P : Nat → Prop) (fallback : Nat) :
    (shortestCost P).getD fallback = fallback ∨ P ((shortestCost P).getD fallback) := by
  have spec := shortestCost_spec P
  cases h : shortestCost P with
  | none => exact .inl rfl
  | some n =>
    rw [h] at spec
    exact .inr spec.1

noncomputable def fromDistance (G : Net V) (s v : V) :=
  shortestCost (SourceCost G.edge s v)

noncomputable def exitDistance (G : Net V) (v : V) :=
  shortestCost (OutletCost G.edge G.outlet v)

/-- Uniform capacities let subtraction of all edge costs commute with clipping. -/
theorem SourceCost.label (w : SourceCost G.edge s v d) (cap : ∀ i, G.cap i = C) :
    SourceWalk G s v (C - d) := by
  induction w with
  | start => simpa [cap] using (SourceWalk.start (G := G) (s := s))
  | @hop x y n k _ link ih =>
    have step := SourceWalk.hop ih link
    rwa [cap y, Nat.min_eq_right (by omega), Nat.sub_sub] at step

theorem SourceWalk.cost (w : SourceWalk G s v a) (cap : ∀ i, G.cap i = C) :
    ∃ d, SourceCost G.edge s v d ∧ a = C - d := by
  induction w with
  | start => exact ⟨0, .start, by simp [cap]⟩
  | @hop x y n k _ link ih =>
    obtain ⟨d, prior, eq⟩ := ih
    have := cap y
    exact ⟨_, .hop prior link, by omega⟩

theorem OutletWalk.cost (w : OutletWalk G v d) : OutletCost G.edge G.outlet v d := by
  induction w with
  | exit port => exact .exit port
  | hop link _ _ ih => exact .hop link ih

/-- If the whole route fits strictly, each suffix does too. -/
theorem OutletCost.admissible (w : OutletCost G.edge G.outlet v d)
    (cap : ∀ i, G.cap i = C) (fits : d < C) : OutletWalk G v d := by
  induction w with
  | exit port => exact .exit port
  | @hop x y n k link _ ih =>
    have := cap y
    exact .hop link (ih (by omega)) (by omega)

/-- The shortest cost of a source-to-exit walk visiting this vertex.
The two legs may visit common vertices. -/
noncomputable def throughDistance (G : Net V) (s v : V) : Option Nat :=
  match fromDistance G s v, exitDistance G v with
  | some x, some y => some (x + y)
  | _, _ => none

/-- Either missing leg makes the through-distance infinite. -/
theorem throughDistance_none (G : Net V) (s v : V) :
    throughDistance G s v = none ↔
      (¬ ∃ x, SourceCost G.edge s v x) ∨ (¬ ∃ y, OutletCost G.edge G.outlet v y) := by
  unfold throughDistance fromDistance exitDistance
  rw [← shortestCost_none, ← shortestCost_none]
  cases shortestCost (SourceCost G.edge s v) <;>
    cases shortestCost (OutletCost G.edge G.outlet v) <;> simp

def uniformSlack (C : Nat) : Option Nat → Nat
| none => 0
| some d => C - d

def withinCapacity (C : Nat) : Option Nat → Bool
| none => false
| some d => decide (d ≤ C)

/-- The vertex counted in the gain has an ordinary walk of total cost
at most C, even when its service contribution at C is still zero. -/
theorem withinCapacity_iff :
    withinCapacity C (throughDistance G s v) = true ↔
      ∃ x y, SourceCost G.edge s v x ∧ OutletCost G.edge G.outlet v y ∧ x + y ≤ C := by
  have left := shortestCost_spec (SourceCost G.edge s v)
  have right := shortestCost_spec (OutletCost G.edge G.outlet v)
  unfold throughDistance fromDistance exitDistance
  cases l : shortestCost (SourceCost G.edge s v) with
  | none =>
    rw [l] at left
    exact ⟨by simp [withinCapacity], fun ⟨x, _, w, _, _⟩ => (left x w).elim⟩
  | some x =>
    rw [l] at left
    cases r : shortestCost (OutletCost G.edge G.outlet v) with
    | none =>
      rw [r] at right
      exact ⟨by simp [withinCapacity], fun ⟨_, y, _, w, _⟩ => (right y w).elim⟩
    | some y =>
      rw [r] at right
      simp only [withinCapacity, decide_eq_true_eq]
      constructor
      · intro le
        exact ⟨x, y, left.1, right.1, le⟩
      · rintro ⟨i, j, fromS, toExit, le⟩
        exact Nat.le_trans (Nat.add_le_add (left.2 i fromS) (right.2 j toExit)) le

variable [DecidableEq V]

theorem Peak.uniform (ep : Peak G s e) (cap : ∀ i, G.cap i = C) (v : V) :
    e v = C - (fromDistance G s v).getD C := by
  unfold fromDistance
  apply Nat.le_antisymm
  · by_cases pos : 0 < e v
    · obtain ⟨d, w, eq⟩ := (ep.attains pos).cost cap
      have := shortestCost_le w C
      omega
    · omega
  · rcases shortestCost_attains (SourceCost G.edge s v) C with fallback | w
    · omega
    · exact (w.label cap).bound ep.stable ep.full

theorem Base.uniform (bp : Base G b) (cap : ∀ i, G.cap i = C) (v : V) :
    b v = min C ((exitDistance G v).getD C) := by
  unfold exitDistance
  have valid := bp.valid v
  have cv := cap v
  apply Nat.le_antisymm
  · by_cases fits : (shortestCost (OutletCost G.edge G.outlet v)).getD C < C
    · rcases shortestCost_attains (OutletCost G.edge G.outlet v) C with fallback | w
      · omega
      · have := (w.admissible cap fits).bound bp.stable
        omega
    · omega
  · by_cases room : b v < G.cap v
    · have := shortestCost_le (bp.attains room).cost C
      omega
    · omega

theorem uniform_contribution (ep : Peak G s e) (bp : Base G b)
    (cap : ∀ i, G.cap i = C) (v : V) :
    e v - b v = uniformSlack C (throughDistance G s v) := by
  rw [ep.uniform cap v, bp.uniform cap v]
  unfold throughDistance
  cases fromDistance G s v <;> cases exitDistance G v <;> simp [uniformSlack] <;> omega

theorem uniform_unreachable (ep : Peak G s e) (bp : Base G b) (cap : ∀ i, G.cap i = C)
    (missing : (¬ ∃ x, SourceCost G.edge s v x) ∨ (¬ ∃ y, OutletCost G.edge G.outlet v y)) :
    e v - b v = 0 := by
  rw [uniform_contribution ep bp cap, (throughDistance_none G s v).mpr missing]
  rfl

/-- Sum the positive parts of C minus the two distances.
An unreachable vertex contributes zero by throughDistance_none. -/
theorem service_uniform (ep : Peak G s e) (bp : Base G b) (cap : ∀ i, G.cap i = C) :
    service G e b = mass G (fun v => uniformSlack C (throughDistance G s v)) := by
  rw [service_mass]
  exact congrArg (mass G) (funext (uniform_contribution ep bp cap))

def Net.atCapacity (G : Net V) (C : Nat) : Net V := { G with cap := fun _ => C }

theorem uniformSlack_succ (C : Nat) (z : Option Nat) :
    uniformSlack (C + 1) z = uniformSlack C z + if withinCapacity C z then 1 else 0 := by
  cases z with
  | none => rfl
  | some d =>
    simp [uniformSlack, withinCapacity]
    split <;> omega

/-- Increasing every buffer by one slot gains exactly one delivery for
each vertex lying on a source-to-exit walk of cost at most C. -/
theorem service_uniform_increment
    (ep : Peak (G.atCapacity C) s e) (bp : Base (G.atCapacity C) b)
    (fp : Peak (G.atCapacity (C + 1)) s f) (cp : Base (G.atCapacity (C + 1)) c) :
    service (G.atCapacity (C + 1)) f c - service (G.atCapacity C) e b =
      (G.nodes.filter (fun v => withinCapacity C (throughDistance G s v))).length := by
  rw [service_uniform fp cp (C := C + 1) (fun _ => rfl),
    service_uniform ep bp (C := C) (fun _ => rfl)]
  let d := throughDistance G s
  suffices total :
      mass G (fun v => uniformSlack (C + 1) (d v)) =
      mass G (fun v => uniformSlack C (d v)) +
        (G.nodes.filter (fun v => withinCapacity C (d v))).length by
    exact Nat.sub_eq_of_eq_add (total.trans (Nat.add_comm _ _))
  unfold mass
  induction G.nodes with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    rw [uniformSlack_succ]
    split <;> (try simp only [List.length_cons]) <;> omega

end Pressure
