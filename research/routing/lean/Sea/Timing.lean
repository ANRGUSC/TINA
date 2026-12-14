import Sea.FixedOrder
import Sea.Line

/-!
Settlement matters even when every offer has the same source.
An m-leaf star starts with one unit at the center and none at the leaves.
Compare the same m+1 offers with and without transfers between them.
-/
namespace Pressure

variable {V : Type} [DecidableEq V] {G : Net V} {x y : Q V}
  {s : V} {ds : List V} {n a : Nat}

private theorem Input.single_source (run : Input G x y ds) (same : ∀ j ∈ ds, j = s) :
    Fill G s x y ds.length := by
  induction run with
  | refl => exact .refl
  | @add x y i is space _ ih =>
    have eq := same i (List.mem_cons_self ..)
    subst i
    exact .add space (ih fun j h => same j (List.mem_cons_of_mem _ h))
  | move step _ ih => exact .move step (ih same)

/-- For a single source, every settled fixed execution is a burst.
Its count therefore obeys the exact single-source storage formula. -/
theorem FixedOrder.burst (p : FixedOrder G x (List.replicate n s) y a)
    (vx : Below x G.cap) (sx : Stable G false x) : Burst G s x n y a := by
  obtain ⟨_, _, sy, keep, lose, split, len, run, full⟩ := p.record vx sx
  have same (j : V) (h : j ∈ keep ++ lose) : j = s :=
    (List.mem_replicate.mp (split.mem_iff.mpr h)).2
  have fill := run.single_source (fun j h => same j (List.mem_append_left _ h))
  rw [len] at fill
  have count := split.length_eq
  rw [List.length_replicate, List.length_append, len] at count
  refine ⟨fill, sy, by omega, ?_⟩
  by_cases empty : lose = []
  · subst lose
    simp at count
    exact .inl count.symm
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil lose empty
    have eq := same j (List.mem_append_right _ hj)
    subst j
    exact .inr (full s hj)

namespace Timing

/-- Consecutive offers with no moves. Each accepted unit immediately
occupies a slot. The output records the final queues and admission count. -/
def consecutive (G : Net V) (s : V) : Nat → Q V → Q V × Nat
  | 0, q => (q, 0)
  | k+1, q =>
    if q s < G.cap s then
      let r := consecutive G s k (inc q s)
      (r.1, r.2 + 1)
    else consecutive G s k q

theorem consecutive_full (full : x s = G.cap s) (n : Nat) :
    consecutive G s n x = (x, 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [consecutive, if_neg (Nat.not_lt.mpr (Nat.le_of_eq full.symm)), ih]

def start (m : Nat) : Q (Fin (m+1)) := fun i => if i = 0 then 1 else 0

/-- Reuse only the vertex enumeration of the line. Each leaf has one
slot, the center has two, and every internal penalty is one. -/
def star (m : Nat) : Net (Fin (m+1)) where
  nodes := List.finRange (m+1)
  distinct := (Line.net (m+1)).distinct
  complete := (Line.net (m+1)).complete
  cap := fun i => start m i + 1
  edge := fun i j h => i = 0 ∧ j ≠ 0 ∧ h = 1
  positive := by rintro _ _ _ ⟨_, _, rfl⟩; decide
  outlet := fun i h => h = start m i

theorem base (m : Nat) : Base (star m) (start m) := by
  refine ⟨fun i => Nat.le_succ _, stable_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rintro i j h ⟨rfl, hj, rfl⟩ _
    simp [start, hj]
  · rintro _ _ _ rfl
    exact Nat.le_refl _
  · intro q _ st i
    exact (stable_iff.mp st).2 rfl i _ rfl

theorem peak (m : Nat) : Peak (star m) 0 (star m).cap := by
  refine ⟨.refl _, stable_cap _, rfl, ?_⟩
  intro q _ st full i
  by_cases center : i = 0
  · subst i
    exact (Nat.le_of_eq full.symm)
  · apply Nat.le_of_not_gt
    intro room
    have gate := (stable_iff.mp st).1 0 i 1 ⟨rfl, center, rfl⟩ room
    simp [star, start, center] at full room
    omega

theorem slots (m : Nat) : room (star m) (start m) (star m).cap = m + 1 := by
  have valid := (base m).valid
  have each : (fun i => (star m).cap i - start m i) = fun _ => 1 := by
    funext i
    exact Nat.add_sub_cancel_left _ _
  have diff := service_mass (star m) (star m).cap (start m)
  rw [service, residue, meet_of_ge valid, each] at diff
  rw [room, join_of_le valid, diff]
  change ((List.finRange (m+1)).map (fun _ => 1)).sum = m + 1
  simp [List.map_const', List.sum_replicate_nat]

/-- Every settled execution accepts the entire word and fills every queue. -/
theorem settled {m a : Nat} {y : Q (Fin (m+1))}
    (p : FixedOrder (star m) (start m) (List.replicate (m+1) 0) y a) :
    y = (star m).cap ∧ a = m + 1 := by
  have bp := base m
  have t := p.burst bp.valid bp.stable.internal
  obtain ⟨count, finish⟩ := (peak m).burst bp.valid bp.stable.internal t
  rw [slots, Nat.min_self] at count
  rw [join_of_le bp.valid, slots] at finish
  exact ⟨finish.mpr (Nat.le_refl _), count⟩

theorem immediate (m : Nat) :
    consecutive (star m) 0 (m+1) (start m) = (inc (start m) 0, 1) := by
  have space : start m 0 < (star m).cap 0 := Nat.lt_succ_self _
  have full : inc (start m) 0 0 = (star m).cap 0 := by simp [inc, star]
  rw [consecutive, if_pos space, consecutive_full full]

/-- The ratio m+1 also holds for deliveries after complete recovery.
Both schedules start and finish at exactly the same live base. -/
theorem separation (m : Nat) :
    consecutive (star m) 0 (m+1) (start m) = (inc (start m) 0, 1) ∧
    FixedOrder (star m) (start m) (List.replicate (m+1) 0) (star m).cap (m+1) ∧
    Run (star m) true (inc (start m) 0) (start m) 1 ∧
    Run (star m) true (star m).cap (start m) (m+1) := by
  have bp := base m
  obtain ⟨y, a, p⟩ := fixed_order_exists bp.valid (List.replicate (m+1) 0)
  obtain ⟨rfl, rfl⟩ := settled p
  have one : Input (star m) (start m) (inc (start m) 0) [0] :=
    .add (Nat.lt_succ_self _) .refl
  exact ⟨immediate m, p, (one.release bp).1, (p.release bp).1⟩

end Timing
end Pressure
