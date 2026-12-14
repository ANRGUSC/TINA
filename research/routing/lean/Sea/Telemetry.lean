import Sea.Distance

/-!
# What an actuator can use

Time starts at zero. A clock first fires at its phase. Reports arriving at
a deadline can be used at that deadline. The forward and return walks are
on a directed control network, independent of data routes. Exact ages use
reliable forwarding on the specified walks with no unpriced waiting.
-/

namespace Routing.Telemetry

open Pressure

structure Clock where
  period : Nat
  phase : Nat
  positive : 0 < period

def Sample (c : Clock) (s : Nat) : Prop :=
  ∃ k, s = c.phase + k * c.period

def Ready (c : Clock) (t delay s : Nat) : Prop :=
  Sample c s ∧ s + delay ≤ t

/-- Finite start-up. A deadline before the first arrival has no timestamp. -/
def latest (c : Clock) (t delay : Nat) : Option Nat :=
  if c.phase + delay ≤ t then
    some (c.phase + (t - (c.phase + delay)) / c.period * c.period)
  else none

def age (c : Clock) (t delay : Nat) : Option Nat :=
  (latest c t delay).map (fun s => t - s)

variable {c : Clock} {s t a d e b h : Nat}

theorem latest_none :
    latest c t d = none ↔ t < c.phase + d := by
  unfold latest
  split <;> simp_all

/-- The selected timestamp was sampled, can arrive, and dominates every
other usable sample. Conversely these properties determine the result. -/
theorem latest_iff :
    latest c t d = some s ↔ Ready c t d s ∧ ∀ z, Ready c t d z → z ≤ s := by
  unfold latest
  split
  · rename_i arrived
    let n := t - (c.phase + d)
    have ok : Ready c t d (c.phase + n / c.period * c.period) :=
      ⟨⟨_, rfl⟩, by have := Nat.div_mul_le_self n c.period; omega⟩
    have bound : ∀ z, Ready c t d z → z ≤ c.phase + n / c.period * c.period := by
      rintro _ ⟨⟨k, rfl⟩, timely⟩
      have le : k ≤ n / c.period := (Nat.le_div_iff_mul_le c.positive).mpr (by omega)
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _
    constructor
    · intro eq
      cases eq
      exact ⟨ok, bound⟩
    · rintro ⟨ready, greatest⟩
      exact congrArg some (Nat.le_antisymm (greatest _ ok) (bound _ ready))
  · constructor
    · intro eq
      contradiction
    · rintro ⟨⟨⟨k, rfl⟩, timely⟩, _⟩
      omega

/-- The next tick would miss the deadline. -/
theorem latest_window :
    latest c t d = some s ↔ Ready c t d s ∧ t < s + c.period + d := by
  rw [latest_iff]
  constructor
  · rintro ⟨⟨⟨k, rfl⟩, timely⟩, greatest⟩
    refine ⟨⟨⟨k, rfl⟩, timely⟩, ?_⟩
    have := c.positive
    apply Classical.byContradiction
    intro late
    have bound := greatest (c.phase + (k+1) * c.period)
      ⟨⟨k+1, rfl⟩, by rw [Nat.succ_mul]; omega⟩
    rw [Nat.succ_mul] at bound
    omega
  · rintro ⟨⟨⟨k, rfl⟩, timely⟩, next⟩
    refine ⟨⟨⟨k, rfl⟩, timely⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, earlier⟩
    by_cases small : j ≤ k
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ small) _
    · have bound := Nat.mul_le_mul_right c.period (show k+1 ≤ j by omega)
      rw [Nat.succ_mul] at bound
      omega

/-- Age consists of transport and hold time, plus the clock residual. -/
theorem age_exact :
    age c t d = some a ↔
      c.phase + d ≤ t ∧ a = d + (t - (c.phase + d)) % c.period := by
  unfold age latest
  split
  · have modEq := Nat.mod_add_div (t - (c.phase + d)) c.period
    rw [Nat.mul_comm c.period] at modEq
    simp only [Option.map, Option.some.injEq]
    omega
  · simp_all <;> omega

theorem age_bounds (ha : age c t d = some a) :
    d ≤ a ∧ a < d + c.period := by
  have := (age_exact.mp ha).2
  have := Nat.mod_lt (t - (c.phase + d)) c.positive
  omega

/-- A faster channel on the same clock always has a sample if the slower
one does. Their timestamps can tie. -/
theorem age_mono (le : d ≤ e) (slow : age c t e = some b) :
    ∃ a, age c t d = some a ∧ a ≤ b := by
  have first := (age_exact.mp slow).1
  unfold age at slow ⊢
  cases old : latest c t e with
  | none => simp [old] at slow
  | some s =>
    cases new : latest c t d with
    | none => have := latest_none.mp new; omega
    | some z =>
      have ok := (latest_iff.mp old).1
      have := (latest_iff.mp new).2 s ⟨ok.1, Nat.le_trans (Nat.add_le_add_left le _) ok.2⟩
      simp only [old, Option.map, Option.some.injEq] at slow
      exact ⟨t - z, rfl, by omega⟩

/-- Every residual, including both ends of the bound, occurs each cycle. -/
theorem age_cycle (c : Clock) (d k r : Nat) (within : r < c.period) :
    age c (c.phase + k * c.period + d + r) d = some (d + r) := by
  have stamp : latest c (c.phase + k * c.period + d + r) d =
      some (c.phase + k * c.period) :=
    latest_window.mpr ⟨⟨⟨k, rfl⟩, by omega⟩, by omega⟩
  simp only [age, stamp, Option.map, Option.some.injEq]
  omega

theorem age_endpoints (c : Clock) (d k : Nat) :
    age c (c.phase + k * c.period + d) d = some d ∧
    age c (c.phase + k * c.period + d + (c.period - 1)) d =
      some (d + (c.period - 1)) :=
  ⟨age_cycle c d k 0 c.positive, age_cycle c d k _ (by have := c.positive; omega)⟩

/-- Keep the timestamp fixed after commitment. A later traversal cannot
retroactively use a newer observation. -/
theorem committed_horizon (stamp : latest c t d = some s) (u : Nat) :
    (age c t d).map (· + u) = some (t + u - s) := by
  have := (latest_iff.mp stamp).1.2
  simp only [age, stamp, Option.map, Option.some.injEq]
  omega

abbrev Link (V : Type) := V → V → Nat → Prop

variable {V : Type} {E : Link V} {r hub u : V}

/-- Concatenation retains direction and adds the delays of the two legs. -/
theorem walk_append (left : SourceCost E r hub d) (right : SourceCost E hub u b) :
    SourceCost E r u (d + b) := by
  induction right with
  | start => exact left
  | hop _ edge ih => rw [← Nat.add_assoc]; exact .hop ih edge

/-- Both legs have to exist. A direct walk bypassing the controller is
not a channel for a new controller decision. -/
def Via (E : Link V) (r hub u : V) (h total : Nat) : Prop :=
  ∃ d b, SourceCost E r hub d ∧ SourceCost E hub u b ∧ total = d + h + b

def Usable (E : Link V) (r hub u : V) (h : Nat) (c : Clock) (t s : Nat) : Prop :=
  ∃ total, Via E r hub u h total ∧ Ready c t total s

noncomputable def graphLatest (E : Link V) (r hub u : V) (h : Nat) (c : Clock) (t : Nat) :
    Option Nat :=
  (shortestCost (Via E r hub u h)).bind (latest c t)

/-- Independent fastest legs attain the minimum total delay. -/
theorem via_min (up : LeastCost (SourceCost E r hub) (some d))
    (down : LeastCost (SourceCost E hub u) (some b)) (h : Nat) :
    shortestCost (Via E r hub u h) = some (d + h + b) := by
  have best := shortestCost_spec (Via E r hub u h)
  have path : Via E r hub u h (d + h + b) := ⟨d, b, up.1, down.1, rfl⟩
  cases eq : shortestCost (Via E r hub u h) with
  | none => exact ((shortestCost_none _).mp eq ⟨_, path⟩).elim
  | some total =>
    rw [eq] at best
    have bound := best.2 _ path
    obtain ⟨i, j, first, second, cost⟩ := best.1
    have := up.2 _ first
    have := down.2 _ second
    exact congrArg some (by omega)

/-- A usable timestamp on any pair of walks is usable on the fastest pair. -/
theorem usable_iff (eq : shortestCost (Via E r hub u h) = some d) :
    Usable E r hub u h c t s ↔ Ready c t d s := by
  have best := shortestCost_spec (Via E r hub u h)
  rw [eq] at best
  constructor
  · rintro ⟨n, path, sample, onTime⟩
    have := best.2 _ path
    exact ⟨sample, by omega⟩
  · exact fun ready => ⟨_, best.1, ready⟩

/-- Latest actually attainable timestamp through this controller. -/
theorem graph_latest :
    graphLatest E r hub u h c t = some s ↔
      Usable E r hub u h c t s ∧ ∀ z, Usable E r hub u h c t z → z ≤ s := by
  unfold graphLatest
  cases eq : shortestCost (Via E r hub u h) with
  | none =>
    constructor
    · intro empty
      contradiction
    · rintro ⟨⟨n, path, _⟩, _⟩
      exact ((shortestCost_none _).mp eq ⟨n, path⟩).elim
  | some d =>
    change latest c t d = some s ↔ _
    simp only [latest_iff, usable_iff eq]

/-- This includes both an unreachable leg and a reachable but late first tick. -/
theorem graph_none :
    graphLatest E r hub u h c t = none ↔ ¬ ∃ s, Usable E r hub u h c t s := by
  constructor
  · rintro empty ⟨s, n, path, ⟨k, rfl⟩, timely⟩
    unfold graphLatest at empty
    cases eq : shortestCost (Via E r hub u h) with
    | none => exact (shortestCost_none _).mp eq ⟨n, path⟩
    | some z =>
      rw [eq] at empty
      have late := latest_none.mp (show latest c t z = none from empty)
      have best := shortestCost_spec (Via E r hub u h)
      rw [eq] at best
      have := best.2 _ path
      omega
  · intro absent
    cases eq : graphLatest E r hub u h c t with
    | none => rfl
    | some s => exact (absent ⟨s, (graph_latest.mp eq).1⟩).elim

/-- Combine clocks observing the same process. Ignore absent reports. -/
def freshest {ι : Type} (rows : List ι) (ages : ι → Option Nat) : Option Nat :=
  (rows.filterMap ages).min?

variable {ι : Type} {rows : List ι} {ages : ι → Option Nat}

theorem freshest_iff :
    freshest rows ages = some a ↔
      (∃ i ∈ rows, ages i = some a) ∧ ∀ i ∈ rows, ∀ b, ages i = some b → a ≤ b := by
  unfold freshest
  rw [List.min?_eq_some_iff Nat.le_refl (by intros; omega) (by intros; omega),
    List.mem_filterMap]
  constructor
  · rintro ⟨found, bound⟩
    exact ⟨found, fun i hi b hb => bound b (List.mem_filterMap.mpr ⟨i, hi, hb⟩)⟩
  · rintro ⟨found, bound⟩
    refine ⟨found, fun b hb => ?_⟩
    obtain ⟨i, hi, eq⟩ := List.mem_filterMap.mp hb
    exact bound i hi b eq

theorem freshest_none :
    freshest rows ages = none ↔ ∀ i ∈ rows, ages i = none := by
  simp [freshest]

/-! An explicit directed control graph for the slot-12 examples. -/

inductive Point where
  | A | B | D | E | relay₁ | relay₂ | C | src

open Point

inductive Wire : Point → Point → Nat → Prop where
  | au : Wire A relay₁ 1
  | uv : Wire relay₁ relay₂ 1
  | vc : Wire relay₂ C 1
  | ev : Wire Point.E relay₂ 1
  | bc : Wire B C 1
  | dc : Wire D C 1
  | cs : Wire C src 1

private def level : Point → Nat
  | A => 4
  | relay₁ | Point.E => 3
  | relay₂ | B | D => 2
  | C => 1
  | src => 0

private theorem grading {x y : Point} (w : SourceCost Wire x y d) :
    level x = level y + d := by
  induction w with
  | start => rfl
  | hop _ edge ih => cases edge <;> simp only [level] at ih ⊢ <;> omega

private theorem minimal {x y : Point} (w : SourceCost Wire x y d) :
    LeastCost (SourceCost Wire x y) (some d) := by
  refine ⟨w, fun n z => ?_⟩
  have := grading w
  have := grading z
  omega

def four (phase : Nat) : Clock := ⟨4, phase, by decide⟩

/-- The graph itself certifies the shortest walks and the returned stamps. -/
theorem mixed_graph :
    [graphLatest Wire B C src 0 (four 2) 12, graphLatest Wire Point.E C src 0 (four 1) 12,
     graphLatest Wire A C src 0 (four 0) 12, graphLatest Wire A C src 0 (four 3) 12,
     graphLatest Wire D C src 0 (four 2) 12] =
    [some 10, some 9, some 8, some 7, some 10] := by
  have down := minimal (.hop .start Wire.cs)
  have wa := minimal (.hop (.hop (.hop .start Wire.au) Wire.uv) Wire.vc)
  have we := minimal (.hop (.hop .start Wire.ev) Wire.vc)
  have wb := minimal (.hop .start Wire.bc)
  have wd := minimal (.hop .start Wire.dc)
  simp only [graphLatest, via_min wa down, via_min we down, via_min wb down, via_min wd down]
  decide

/-- A single extra control hop need not make a report older if phases differ. -/
theorem mixed_ages :
    [age (four 2) 12 2, age (four 1) 12 3, age (four 0) 12 4, age (four 3) 12 4] =
      [some 2, some 3, some 4, some 5] ∧
    age (four 3) 12 2 = some 5 ∧ age (four 1) 12 3 = some 3 ∧
    freshest [age (four 3) 12 4, age (four 2) 12 2] id = some 2 := by decide

/-- Entry FIFO backlogs 1, 2, 0. Service at the exit starts one slot
after the backlog has cleared. -/
theorem fifo_horizons :
    [(age (four 3) 12 4).map (· + (1 + 1)), (age (four 2) 12 2).map (· + (2 + 1)),
     (age (four 2) 12 2).map (· + (0 + 1))] = [some 7, some 5, some 3] := by decide

end Routing.Telemetry
