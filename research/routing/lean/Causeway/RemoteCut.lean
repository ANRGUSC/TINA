import Sea.RemoteControl
import Sea.Remote

/-! Mixed clocks, a held route and a finite buffer on one directed control graph. -/

namespace ControllerExamples.Cut

open Forecast Remote Routing Routing.Telemetry Routing.Telemetry.Point

/-- B reports in slots 0,4,... A reports in slots 1,5,...
Both sensors can decode the same working port. Count the return command.
If neither has arrived, both parties still know the initial state. -/
def opportunity (t : Nat) : Use :=
  ⟨t, min ((age (four 0) t 2).getD t) ((age (four 1) t 4).getD t)⟩

theorem from_graph (t : Nat) :
    (opportunity t).age =
      min (((graphLatest Wire B C src 0 (four 0) t).map (t - ·)).getD t)
          (((graphLatest Wire A C src 0 (four 1) t).map (t - ·)).getD t) := by
  have down := wire_min (.hop .start Wire.cs)
  have wa := wire_min (.hop (.hop (.hop .start Wire.au) Wire.uv) Wire.vc)
  have wb := wire_min (.hop .start Wire.bc)
  unfold graphLatest
  rw [via_min wb down, via_min wa down]
  rfl

def firstSeven : List Use := [1,2,3,4,5,6,7].map opportunity
def eighth : Use := opportunity 8
def lastAck : List Use := firstSeven.map feedback

theorem delays_and_errors :
    (firstSeven ++ [eighth]).map Use.age = [1,2,3,4,4,2,3,4] ∧
    floor 3 1 8 firstSeven = 184320 ∧ floor 3 1 8 lastAck = 114688 ∧
    floor 3 1 8 (firstSeven ++ [eighth]) = 215040 := by decide

private theorem wellFormed : Good 8 firstSeven ∧ Good 8 lastAck := by
  constructor <;> intro x hx <;>
    simp only [firstSeven, lastAck, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold Valid <;> decide

/-- The remote optimizes with every bit through each newest measurement,
even if some of these bits were never sampled. Capacity is two. -/
theorem mixed_win (h : History) (p : Use → History → Bool) :
    Commitment.Win (worlds 3 1 8 h)
      (schedule 8 (firstSeven ++ [eighth]) (active p))
      (schedule 8 (lastAck ++ [feedback eighth]) holdLast) 1 := by
  exact Remote.compare h (by decide) wellFormed.1 (by unfold Valid; decide)
    wellFormed.2 (by unfold Valid; decide) (by decide) 1 (by decide) (by decide) (by decide) p

/-- A different pair of sensors, on the same wires. B reports each slot.
C also observes directly at times 1,5,... . Slot two now has a fresh bit.
Require the installed port to persist for the first two service slots. -/
theorem held_marker (h : History) :
    (¬ ∀ p : Strategy, Implements Wire C 1 twoSensors p →
        queueMass 3 1 2 h ack (drops 0) < queueMass 3 1 2 h p (drops 0)) ∧
    (∀ p : Strategy, Implements Wire C 1 twoSensors p →
      Follows (fun j => decide (j % 2 = 1)) 3 p → Active p →
        queueMass 3 1 2 h ack (drops 0) < queueMass 3 1 2 h p (drops 0) ∧
        LowerCost 3 1 2 0 h p) := by
  have pos : Positive Wire := by intro _ _ _ edge; cases edge <;> decide
  have valid : Timing Wire C 1 twoSensors := periodic_timing (by intros; omega)
  refine ⟨(two_sensor_cost h).1, ?_⟩
  intro p impl obey work
  exact joint_win pos valid _ _ _ _ (by decide) (by decide) h _
    (.inl ⟨by decide, 2, by decide, by decide, by decide⟩) impl obey work

end ControllerExamples.Cut
