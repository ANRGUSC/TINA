import Sea.Cone
import Sea.StrictForecast

/-!
# From a directed control network to a strict physical queue loss

The input in slot z at v may encode any function of the binary history
up to its assigned stamp. A missing stamp allows only fixed data.
Messages, processor memory and decisions depend on that field by the
local causal rules. Acknowledgments, proxies and measurements of queues
that depend on the binary history must respect the same limits.
-/

namespace Routing.Telemetry

open Pressure Forecast

abbrev Stamps (V : Type) := V → Nat → Option Nat
abbrev Encoder (V I : Type) := V → Nat → Option History → I

variable {V I S : Type} {E : Link V} {hub : V} {stamp : Stamps V}
  {lag j m n : Nat} {p : Strategy}

/-- Every primitive input in the decision cone has at least m missing
innovations beyond the current one. A missing reading is harmless. -/
def Cut (E : Link V) (hub : V) (lag : Nat) (stamp : Stamps V) (j m : Nat) : Prop :=
  ∀ v z d q, SourceCost E v hub d → z + d + lag ≤ j →
    stamp v z = some q → q + 1 + m ≤ j

/-- A primitive cannot depend on future signs. The decision at j precedes
innovation j, including when the controller itself has a local sensor. -/
structure Timing (E : Link V) (hub : V) (lag : Nat) (stamp : Stamps V) : Prop where
  past : ∀ v z q, stamp v z = some q → q ≤ z
  prior : ∀ j, 0 < j → Cut E hub lag stamp j 0

theorem timing_of_lag (past : ∀ v z q, stamp v z = some q → q ≤ z) (wait : 0 < lag) :
    Timing E hub lag stamp := by
  refine ⟨past, ?_⟩
  intro j _ v z d q _ le eq
  have := past v z q eq
  omega

/-- Evaluate inputs from a history ending at T. Entries with q > T
are immaterial to commands whose cones end by T. -/
def field (stamp : Stamps V) (encode : Encoder V I) (T : Nat) (w : History) : Inputs V I :=
  fun v z => encode v z ((stamp v z).map fun q => rewind (T - q) w)

/-- The same encoding and command rule are used on every history and slot. -/
def strategy (stamp : Stamps V) (encode : Encoder V I)
    (cmd : Inputs V I → Nat → Option Bool) : Strategy :=
  fun j w => cmd (field stamp encode (j-1) w) j

def Implements (E : Link V) (hub : V) (lag : Nat) (stamp : Stamps V) (p : Strategy) :
    Prop :=
  Timing E hub lag stamp ∧
  ∃ (I S : Type) (encode : Encoder V I) (run : Processor V I S)
    (cmd : Inputs V I → Nat → Option Bool),
    Causal E run ∧ Issued run hub lag cmd ∧ p = strategy stamp encode cmd

/-- Evaluation on the true full trace agrees with evaluation on the
pre-slot prefix. Inaccessible future entries cannot affect the decision. -/
theorem full_trace (pos : Positive E) (timing : Timing E hub lag stamp)
    {run : Processor V I S} {cmd : Inputs V I → Nat → Option Bool}
    (localRule : Causal E run) (issued : Issued run hub lag cmd)
    (encode : Encoder V I) (H : Nat) (w : History) (start : 0 < j) (finish : j ≤ H) :
    cmd (field stamp encode H w) j =
      strategy stamp encode cmd j (rewind (H - (j-1)) w) := by
  unfold strategy
  refine common_prefix pos localRule issued (T := j) ?_ j (Nat.le_refl _)
  intro v z d path le
  unfold field
  cases eq : stamp v z with
  | none => rfl
  | some q =>
    have := timing.prior j start v z d q path le eq
    simp only [Option.map, ← rewind_add, show H - (j-1) + (j-1-q) = H-q by omega]

/-- A graph and timestamp condition forces a functional dependence bound
on every controller, including processors with arbitrary memory. -/
theorem cut_sealed (pos : Positive E) (impl : Implements E hub lag stamp p)
    (cut : Cut E hub lag stamp j m) : Sealed m (p j) := by
  obtain ⟨_, _, _, encode, run, cmd, localRule, issued, rfl⟩ := impl
  intro x y eq
  unfold strategy
  refine common_prefix pos localRule issued (T := j) ?_ j (Nat.le_refl _)
  intro v z d path le
  unfold field
  cases est : stamp v z with
  | none => rfl
  | some q =>
    have bound := cut v z d q path le est
    have old : m ≤ j-1-q := by omega
    simp only [Option.map]
    rw [← Nat.add_sub_of_le old, rewind_add, rewind_add, eq]

theorem cut_blind (pos : Positive E) (impl : Implements E hub lag stamp p)
    (cut : Cut E hub lag stamp j 1) : BlindAt p j :=
  fun h => cut_sealed pos impl cut (Forecast.step h false) (Forecast.step h true) rfl

/-- Idling is permitted. There are n+1 offers and buffer capacity k+1. -/
theorem cut_drops (pos : Positive E) (impl : Implements E hub lag stamp p)
    (cut : Cut E hub lag stamp j 1) (s f k : Nat) (hf : 0 < f) (hs : f < s)
    (h : History) (early : 2 ≤ j) (late : j ≤ n) (long : k+2 ≤ n) :
    queueMass s f n h ack (Routing.drops k) < queueMass s f n h p (Routing.drops k) :=
  drops_strict s f k hf hs p n j h early late long (cut_blind pos impl cut)

/-- With mandatory attempts, the last slot counts and capacity is arbitrary. -/
theorem cut_pooled (pos : Positive E) (impl : Implements E hub lag stamp p)
    (cut : Cut E hub lag stamp j 1) (s f k : Nat) (hf : 0 < f) (hs : f < s)
    (h : History) (active : Active p) (early : 2 ≤ j) (late : j ≤ n+1) :
    LowerCost s f n k h p :=
  pooled_strict s f n k hf hs h p active j early late (cut_blind pos impl cut)

/-- Under valid timing, failure of the cut is exactly the existence of
a timely input allowed to encode the immediately preceding sign. -/
theorem no_cut_iff (timing : Timing E hub lag stamp) (start : 0 < j) :
    ¬ Cut E hub lag stamp j 1 ↔
      ∃ v z d, SourceCost E v hub d ∧ z + d + lag ≤ j ∧ stamp v z = some (j-1) := by
  constructor
  · intro missing
    apply Classical.byContradiction
    intro none
    apply missing
    intro v z d q path le eq
    have := timing.prior j start v z d q path le eq
    by_cases last : q = j-1
    · exact (none ⟨v, z, d, path, le, last ▸ eq⟩).elim
    · omega
  · rintro ⟨v, z, d, path, le, eq⟩ cut
    have := cut v z d _ path le eq
    omega

/-- One flag per timestamp. A flag means a true bit bearing that
timestamp has reached the node. The protocol is shared across all slots. -/
private def flags (E : Link V) (stamp : Stamps V) : Processor V Bool (Nat → Prop) :=
  fun x v t q => flood E (fun r z bit => stamp r z = some q ∧ bit = true) x v t

private theorem flags_causal : Causal E (flags E stamp) := by
  intro x y v t here prior inbox
  funext q
  exact flooding_causal E (fun r z bit => stamp r z = some q ∧ bit = true)
    x y v t here (fun z le => congrFun (prior z le) q)
      (fun r d z e le => congrFun (inbox r d z e le) q)

private def readFlag (E : Link V) (hub : V) (lag : Nat) (stamp : Stamps V)
    (x : Inputs V Bool) (j : Nat) : Prop :=
  ∃ z, z + lag ≤ j ∧ flags E stamp x hub z (j-1)

open Classical in
private noncomputable def answer (E : Link V) (hub : V) (lag : Nat) (stamp : Stamps V)
    (b : Bool) (n : Nat) (x : Inputs V Bool) (j : Nat) : Option Bool :=
  if 2 ≤ j ∧ j ≤ n then some (decide (readFlag E hub lag stamp x j)) else some b

private theorem answer_issued (b : Bool) (n : Nat) :
    Issued (flags E stamp) hub lag (answer E hub lag stamp b n) := by
  classical
  intro x y j equal
  have same : readFlag E hub lag stamp x j = readFlag E hub lag stamp y j := by
    apply propext
    constructor
    · rintro ⟨z, le, flag⟩
      exact ⟨z, le, (congrFun (equal z le) _).mp flag⟩
    · rintro ⟨z, le, flag⟩
      exact ⟨z, le, (congrFun (equal z le) _).mpr flag⟩
  unfold answer
  split
  · apply congrArg some
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq, same]
  · rfl

private def sendSign : Encoder V Bool :=
  fun _ _ input => (input.map History.now).getD false

private theorem read_sign (timing : Timing E hub lag stamp) (start : 0 < j)
    (available : ¬ Cut E hub lag stamp j 1) (w : History) :
    readFlag E hub lag stamp (field stamp sendSign (j-1) w) j ↔ w.now = true := by
  constructor
  · rintro ⟨_, _, v, z, _, _, _, eq, hit⟩
    simpa [field, eq, sendSign, rewind] using hit
  · intro hit
    obtain ⟨v, z, d, path, le, eq⟩ := (no_cut_iff timing start).mp available
    exact ⟨z+d, le, v, z, d, path, Nat.le_refl _, eq,
      by simp [field, eq, sendSign, rewind, hit]⟩

/-- If all relevant slots have a reporter, one causal protocol copies
the last-sign predictor throughout the interval, for either initial sign. -/
theorem imitate_controller (timing : Timing E hub lag stamp) (b : Bool) (n : Nat)
    (available : ¬ ∃ j, 2 ≤ j ∧ j ≤ n ∧ Cut E hub lag stamp j 1) :
    Implements E hub lag stamp (imitate b n) := by
  classical
  refine ⟨timing, Bool, Nat → Prop, sendSign, flags E stamp, answer E hub lag stamp b n,
    flags_causal, answer_issued b n, ?_⟩
  funext j w
  by_cases inside : 2 ≤ j ∧ j ≤ n
  · have fresh : ¬ Cut E hub lag stamp j 1 :=
      fun late => available ⟨j, inside.1, inside.2, late⟩
    simp only [imitate, strategy, answer, if_pos inside, Option.some.injEq]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact (read_sign timing (by omega) fresh w).symm
  · simp only [imitate, strategy, answer, if_neg inside]

/-- The network also allows any precomputed schedule. -/
theorem open_loop (timing : Timing E hub lag stamp) (a : Nat → Option Bool) :
    Implements E hub lag stamp (fun j _ => a j) :=
  ⟨timing, Unit, Unit, fun _ _ _ => (), fun _ _ _ => (), fun _ j => a j,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, rfl⟩

/-- Sharp for sensors free to transmit the available state. The strict
drop threshold needs at least one hidden predecessor before the final slot. -/
theorem graph_drops_iff (pos : Positive E) (timing : Timing E hub lag stamp)
    (s f k n : Nat) (hf : 0 < f) (hs : f < s) (h : History) :
    (∀ p : Strategy, Implements E hub lag stamp p →
      queueMass s f n h ack (Routing.drops k) < queueMass s f n h p (Routing.drops k)) ↔
    k+2 ≤ n ∧ ∃ j, 2 ≤ j ∧ j ≤ n ∧ Cut E hub lag stamp j 1 := by
  constructor
  · intro strict
    constructor
    · have worse := strict (script h.now)
        (open_loop timing (fun j => some (alternate h.now j)))
      unfold queueMass at worse
      by_cases short : n ≤ k
      · rw [drops_value, drops_value, below_capacity _ _ _ _ _ _ _ _ (by omega),
          below_capacity _ _ _ _ _ _ _ _ (by omega)] at worse
        omega
      by_cases edge : n = k+1
      · subst n
        have pair := drops_boundary s f k h
        rw [pair.1, pair.2] at worse
        omega
      omega
    · apply Classical.byContradiction
      intro none
      have worse := strict _ (imitate_controller timing h.now n none)
      unfold queueMass at worse
      rw [drops_value, drops_value, ack_value, imitate_value] at worse
      omega
  · rintro ⟨long, j, early, late, cut⟩ p impl
    exact cut_drops pos impl cut s f k hf hs h early late long

/-- For mandatory attempts a cut on the last slot is already sufficient.
The comparison pools total transmissions over positive deliveries. -/
theorem graph_pooled_iff (pos : Positive E) (timing : Timing E hub lag stamp)
    (s f k n : Nat) (hf : 0 < f) (hs : f < s) (h : History) :
    (∀ p : Strategy, Implements E hub lag stamp p → Active p → LowerCost s f n k h p) ↔
      ∃ j, 2 ≤ j ∧ j ≤ n+1 ∧ Cut E hub lag stamp j 1 := by
  constructor
  · intro strict
    apply Classical.byContradiction
    intro none
    exact imitate_tie s f n k h
      (strict _ (imitate_controller timing h.now (n+1) none) (imitate_active _ _))
  · rintro ⟨j, early, late, cut⟩ p impl active
    exact cut_pooled pos impl cut s f k hf hs h active early late

/-! Periodic measurements and the graph's actual timestamps. -/

open Classical in
noncomputable def periodic (sensor : V → Prop) (clock : V → Clock) : Stamps V :=
  fun v z => if sensor v ∧ Sample (clock v) z then some z else none

variable {sensor : V → Prop} {clock : V → Clock}

theorem periodic_iff :
    Cut E hub lag (periodic sensor clock) j m ↔
      ∀ v z d, sensor v → Sample (clock v) z → SourceCost E v hub d →
        z + d + lag ≤ j → z + 1 + m ≤ j := by
  constructor
  · intro cut v z d active sample path le
    exact cut v z d z path le (by simp [periodic, active, sample])
  · intro timely v z d q path le eq
    unfold periodic at eq
    split at eq
    · rename_i fires
      cases eq
      exact timely v z d fires.1 fires.2 path le
    · contradiction

/-- A sufficient bound independent of clock phase. -/
theorem periodic_cut (far : ∀ v d, sensor v → SourceCost E v hub d → 1+m ≤ d+lag) :
    Cut E hub lag (periodic sensor clock) j m := by
  apply periodic_iff.mpr
  intro v z d active _ path le
  have := far v d active path
  omega

theorem periodic_timing (wait : ∀ v d, sensor v → SourceCost E v hub d → 1 ≤ d+lag) :
    Timing E hub lag (periodic sensor clock) := by
  refine ⟨?_, fun _ _ => periodic_cut wait⟩
  intro v z q eq
  unfold periodic at eq
  split at eq
  · cases eq
    exact Nat.le_refl _
  · contradiction

/-- Exact test by the end of each source's usable history. A source with
no usable sample imposes no restriction on the cut. -/
theorem periodic_graph {u : V} {b h : Nat}
    (down : LeastCost (SourceCost E hub u) (some b)) :
    Cut E hub (h+b) (periodic sensor clock) j m ↔
      ∀ v z, sensor v → graphLatest E v hub u h (clock v) j = some z → z + 1 + m ≤ j := by
  rw [periodic_iff]
  constructor
  · intro bound v z active latestEq
    obtain ⟨_, ⟨d, k, up, path, rfl⟩, sample, timely⟩ := (graph_latest.mp latestEq).1
    have := down.2 k path
    exact bound v z d active sample up (by omega)
  · intro bound v z d active sample path timely
    have usable : Usable E v hub u h (clock v) j z :=
      ⟨_, ⟨d, b, path, down.1, rfl⟩, sample, by omega⟩
    cases eq : graphLatest E v hub u h (clock v) j with
    | none => exact ((graph_none.mp eq) ⟨z, usable⟩).elim
    | some t =>
      have := (graph_latest.mp eq).2 z usable
      have := bound v t active eq
      omega

open Point

/-- Reporter B measures every slot. The controller's local sensor
measures at 1, 5, 9, ... . Sending the command to src takes one slot. -/
noncomputable def twoSensors : Stamps Point :=
  periodic (fun v => v = B ∨ v = C)
    (fun v => match v with | C => four 1 | _ => ⟨1, 0, by decide⟩)

theorem two_sensor_cut : ¬ Cut Wire C 1 twoSensors 2 1 ∧ Cut Wire C 1 twoSensors 3 1 := by
  constructor
  · intro cut
    have localTick : Sample (four 1) 1 := ⟨0, rfl⟩
    have := (periodic_iff.mp cut) C 1 0 (.inr rfl) localTick .start (by decide)
    omega
  · apply periodic_iff.mpr
    intro v z d active tick path le
    rcases active with rfl | rfl
    · have := (wire_min (.hop .start Wire.bc)).2 d path
      omega
    · obtain ⟨k, eq⟩ := tick
      change z = 1 + k * 4 at eq
      omega

/-- Flip probability 1/4 and a single buffer slot. The third command can
force extra work in a three-offer burst. Only a fourth offer makes the
hidden state at the third command force additional drops. -/
theorem two_sensor_cost (h : History) :
    (¬ ∀ p : Strategy, Implements Wire C 1 twoSensors p →
      queueMass 3 1 2 h ack (Routing.drops 0) < queueMass 3 1 2 h p (Routing.drops 0)) ∧
    (∀ p : Strategy, Implements Wire C 1 twoSensors p → Active p → LowerCost 3 1 2 0 h p) ∧
    (∀ p : Strategy, Implements Wire C 1 twoSensors p →
      queueMass 3 1 3 h ack (Routing.drops 0) < queueMass 3 1 3 h p (Routing.drops 0)) := by
  have pos : Positive Wire := by intro _ _ _ edge; cases edge <;> decide
  have valid : Timing Wire C 1 twoSensors := periodic_timing (by intros; omega)
  obtain ⟨fresh, old⟩ := two_sensor_cut
  rw [graph_drops_iff pos valid _ _ _ _ (by decide) (by decide),
      graph_pooled_iff pos valid _ _ _ _ (by decide) (by decide),
      graph_drops_iff pos valid _ _ _ _ (by decide) (by decide)]
  refine ⟨?_, ⟨3, by decide, by decide, old⟩, by decide, 3, by decide, by decide, old⟩
  rintro ⟨_, j, lo, hi, cut⟩
  have eq : j = 2 := by omega
  exact fresh (eq ▸ cut)

end Routing.Telemetry
