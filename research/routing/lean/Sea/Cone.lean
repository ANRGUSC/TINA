import Sea.Telemetry

/-!
# A backward cone for arbitrary stateful processors

An input field includes every exogenous reading, initial datum and private
coin at its point of entry. The processor state includes whatever is kept
or sent. The rule may depend on earlier states and incoming messages,
including their timing or absence. Edges have positive integral delay.
A lag of h+b reserves time for computation and command transmission.
-/

namespace Routing.Telemetry

open Pressure

abbrev Inputs (V I : Type) := V → Nat → I

abbrev Processor (V I S : Type) := Inputs V I → V → Nat → S

variable {V I S A : Type}

def Positive (E : Link V) : Prop :=
  ∀ u v k, E u v k → 0 < k

/-- Local determinism. Equal present inputs, earlier local states and
eligible upstream states force the same new state. -/
def Causal (E : Link V) (run : Processor V I S) : Prop :=
  ∀ x y v t, x v t = y v t →
    (∀ s, s < t → run x v s = run y v s) →
    (∀ u k s, E u v k → s + k ≤ t → run x u s = run y u s) →
    run x v t = run y v t

/-- Commands may use the entire controller history available before the
reserved lag. The definition precludes any later local override. -/
def Issued (run : Processor V I S) (hub : V) (lag : Nat) (cmd : Inputs V I → Nat → A) :
    Prop :=
  ∀ x y t, (∀ s, s + lag ≤ t → run x hub s = run y hub s) → cmd x t = cmd y t

def SameCone (E : Link V) (hub : V) (lag : Nat) (x y : Inputs V I) (T : Nat) : Prop :=
  ∀ r s d, SourceCost E r hub d → s + d + lag ≤ T → x r s = y r s

variable {E : Link V} {run : Processor V I S} {cmd : Inputs V I → Nat → A}
  {r hub : V} {lag T s t d : Nat} {x y : Inputs V I}

/-- Equality propagates to every state in the cone, even around cycles. -/
theorem observation_eq (pos : Positive E) (localRule : Causal E run)
    (same : SameCone E hub lag x y T)
    (path : SourceCost E r hub d) (timely : t + d + lag ≤ T) :
    run x r t = run y r t := by
  induction t using Nat.strongRecOn generalizing r d with
  | ind t ih =>
    apply localRule
    · exact same r t d path timely
    · intro s prior
      exact ih s prior path (by omega)
    · intro u k s edge allowed
      have := pos _ _ _ edge
      have link : SourceCost E u r k := by
        simpa using SourceCost.hop SourceCost.start edge
      exact ih s (by omega) (walk_append link path) (by omega)

/-- Coupled inputs imply a whole common prefix, for any such processor. -/
theorem common_prefix (pos : Positive E) (localRule : Causal E run)
    (issued : Issued run hub lag cmd) (same : SameCone E hub lag x y T) :
    ∀ t ≤ T, cmd x t = cmd y t := by
  intro t bound
  apply issued
  intro z available
  exact observation_eq pos localRule same .start (by omega)

/-- Every distinguishing command needs a differing primitive input
with a walk that can reach it in time. -/
theorem first_difference (pos : Positive E) (localRule : Causal E run)
    (issued : Issued run hub lag cmd) (diff : cmd x T ≠ cmd y T) :
    ∃ r s d, SourceCost E r hub d ∧ s + d + lag ≤ T ∧ x r s ≠ y r s := by
  apply Classical.byContradiction
  intro none
  apply diff
  refine common_prefix pos localRule issued (T := T) ?_ T (Nat.le_refl _)
  intro r s d path bound
  exact Classical.byContradiction fun ne => none ⟨r, s, d, path, bound, ne⟩

/-- A processor that remembers and forwards one flag. A single matching
event anywhere upstream sets it, subject to propagation time. -/
def flood (E : Link V) (mark : V → Nat → I → Prop) (x : Inputs V I) (v : V) (t : Nat) :
    Prop :=
  ∃ r s d, SourceCost E r v d ∧ s + d ≤ t ∧ mark r s (x r s)

private theorem transfer {mark : V → Nat → I → Prop} {v : V}
    (here : x v t = y v t)
    (prior : ∀ z, z < t → flood E mark x v z = flood E mark y v z)
    (inbox : ∀ u k z, E u v k → z + k ≤ t → flood E mark x u z = flood E mark y u z) :
    flood E mark x v t → flood E mark y v t := by
  rintro ⟨r, s, d, path, timely, flag⟩
  cases path with
  | start =>
    by_cases now : s = t
    · subst s
      rw [here] at flag
      exact ⟨_, _, _, .start, timely, flag⟩
    · have seen : flood E mark x v s := ⟨_, _, _, .start, Nat.le_refl _, flag⟩
      rw [prior s (by omega)] at seen
      obtain ⟨a, z, n, w, le, hit⟩ := seen
      exact ⟨a, z, n, w, by omega, hit⟩
  | @hop u v n k path edge =>
    have seen : flood E mark x u (s + n) := ⟨_, _, _, path, Nat.le_refl _, flag⟩
    rw [inbox u k _ edge (by omega)] at seen
    obtain ⟨a, z, i, w, le, hit⟩ := seen
    exact ⟨a, z, i+k, .hop w edge, by omega, hit⟩

theorem flooding_causal (E : Link V) (mark : V → Nat → I → Prop) :
    Causal E (flood E mark) := by
  intro x y v t here prior inbox
  exact propext ⟨transfer here prior inbox,
    transfer here.symm (fun a ha => (prior a ha).symm)
      (fun u k z e le => (inbox u k z e le).symm)⟩

/-- Sharpness for the unrestricted class. A flag specific to one
distinguishing event suffices. Fixed protocols may reveal less. -/
theorem can_distinguish (path : SourceCost E r hub d) (timely : s + d + lag ≤ T)
    (diff : x r s ≠ y r s) :
    ∃ (f : Processor V I Prop) (p : Inputs V I → Nat → Prop),
      Causal E f ∧ Issued f hub lag p ∧ p x T ≠ p y T := by
  let mark : V → Nat → I → Prop := fun v z i => v = r ∧ z = s ∧ i = x r s
  let f := flood E mark
  let p : Inputs V I → Nat → Prop := fun w t => ∃ z, z + lag ≤ t ∧ f w hub z
  refine ⟨f, p, flooding_causal _ _, ?_, ?_⟩
  · intro a b t same
    apply propext
    constructor
    · rintro ⟨z, le, seen⟩
      exact ⟨z, le, (same z le).mp seen⟩
    · rintro ⟨z, le, seen⟩
      exact ⟨z, le, (same z le).mpr seen⟩
  · have hit : p x T := ⟨s+d, timely, r, s, d, path, Nat.le_refl _, rfl, rfl, rfl⟩
    intro eq
    obtain ⟨z, _, a, b, _, _, _, ha, hb, value⟩ := eq.mp hit
    subst a b
    exact diff value.symm

/-- Agreement in the cone is exactly agreement of all possible command
prefixes when reliable forwarding is permitted. -/
theorem cone_iff (pos : Positive E) :
    SameCone E hub lag x y T ↔
      ∀ (S A : Type) (f : Processor V I S) (p : Inputs V I → Nat → A),
        Causal E f → Issued f hub lag p → ∀ t ≤ T, p x t = p y t := by
  constructor
  · exact fun same _ _ _ _ localRule issued => common_prefix pos localRule issued same
  · intro all r s d path timely
    apply Classical.byContradiction
    intro ne
    obtain ⟨f, p, localRule, issued, diff⟩ := can_distinguish path timely ne
    exact diff (all _ _ f p localRule issued T (Nat.le_refl _))

/-- All arrival times of primitive differences, including the command lag. -/
def Arrival (E : Link V) (hub : V) (lag : Nat) (x y : Inputs V I) (time : Nat) : Prop :=
  ∃ r s d, SourceCost E r hub d ∧ x r s ≠ y r s ∧ time = s + d + lag

/-- A single differing source with a known first differing tick. More
generally, use the least arrival across all possible sources. -/
theorem single_source (up : LeastCost (SourceCost E r hub) (some d))
    (diff : x r s ≠ y r s)
    (support : ∀ v z, x v z ≠ y v z → v = r ∧ s ≤ z) (lag : Nat) :
    LeastCost (Arrival E hub lag x y) (some (s + d + lag)) := by
  refine ⟨⟨r, s, d, up.1, diff, rfl⟩, ?_⟩
  rintro _ ⟨v, z, k, walk, ne, rfl⟩
  obtain ⟨rfl, later⟩ := support v z ne
  have := up.2 _ walk
  omega

/-- All earlier commands must agree under positive link delays. A
distinction is attainable at the first arrival itself. -/
theorem first_time (first : LeastCost (Arrival E hub lag x y) (some t)) :
    (∀ T, SameCone E hub lag x y T ↔ T < t) ∧
    ∃ (f : Processor V I Prop) (p : Inputs V I → Nat → Prop),
      Causal E f ∧ Issued f hub lag p ∧ p x t ≠ p y t := by
  obtain ⟨r, z, k, walk, ne, eq⟩ := first.1
  refine ⟨?_, can_distinguish walk (by omega) ne⟩
  intro T
  constructor
  · intro same
    exact Nat.lt_of_not_ge fun le => ne (same _ _ _ walk (by omega))
  · intro early v s d path le
    apply Classical.byContradiction
    intro diff
    have := first.2 (s+d+lag) ⟨v, s, d, path, diff, rfl⟩
    omega

theorem no_arrival :
    LeastCost (Arrival E hub lag x y) none ↔ ∀ T, SameCone E hub lag x y T := by
  constructor
  · intro never T v z n walk _
    exact Classical.byContradiction fun ne => never _ ⟨v, z, n, walk, ne, rfl⟩
  · rintro same _ ⟨v, z, n, walk, ne, rfl⟩
    exact ne (same _ v z n walk (Nat.le_refl _))

/-- Mask an input field between its scheduled measurements. -/
def readings (clocks : V → Clock) (x : Inputs V I) : Inputs V (Option I) :=
  fun v z => if latest (clocks v) z 0 = some z then some (x v z) else none

private theorem tick (c : Clock) (s : Nat) :
    latest c s 0 = some s ↔ Sample c s := by
  rw [latest_window]
  have := c.positive
  exact ⟨fun ready => ready.1.1, fun sample => ⟨⟨sample, by omega⟩, by omega⟩⟩

variable {u : V} {h b : Nat}

/-- With periodic reports as the only varying primitives, the cone
contains exactly the samples usable by the actuator. -/
theorem readings_cone (down : LeastCost (SourceCost E hub u) (some b))
    (clocks : V → Clock) :
    SameCone E hub (h+b) (readings clocks x) (readings clocks y) T ↔
      ∀ v z, Usable E v hub u h (clocks v) T z → x v z = y v z := by
  constructor
  · rintro same v z ⟨_, ⟨d, j, up, walk, rfl⟩, sample, timely⟩
    have := down.2 j walk
    have eq := same v z d up (by omega)
    simpa only [readings, if_pos ((tick _ _).mpr sample), Option.some.injEq] using eq
  · intro agree v z d path timely
    unfold readings
    split
    · rename_i fires
      exact congrArg some (agree v z ⟨_, ⟨d, b, path, down.1, rfl⟩,
        (tick _ _).mp fires, by omega⟩)
    · rfl

/-- A timestamp specifies the end of the available history, with all
earlier ticks retained. No sufficiency of its value alone is assumed. -/
theorem readings_prefix (down : LeastCost (SourceCost E hub u) (some b))
    (clocks : V → Clock) :
    SameCone E hub (h+b) (readings clocks x) (readings clocks y) T ↔
      ∀ v z, graphLatest E v hub u h (clocks v) T = some z →
        ∀ s ≤ z, Sample (clocks v) s → x v s = y v s := by
  rw [readings_cone down]
  constructor
  · intro agree v z eq s le measured
    obtain ⟨n, route, _, timely⟩ := (graph_latest.mp eq).1
    exact agree v s ⟨n, route, measured, by omega⟩
  · intro same v s usable
    cases eq : graphLatest E v hub u h (clocks v) T with
    | none => exact ((graph_none.mp eq) ⟨s, usable⟩).elim
    | some z =>
      have le := (graph_latest.mp eq).2 s usable
      obtain ⟨_, _, sample, _⟩ := usable
      exact same v z eq s le sample

end Routing.Telemetry
