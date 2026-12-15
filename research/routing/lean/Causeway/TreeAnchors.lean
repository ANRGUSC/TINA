import Causeway.TreeExample
import Hybrid.Estimator
import Sea.TreeLag

/-! The simulator supplies counts. Kernel checks below concern the
arithmetic, the two window traces and the prior theorem instantiation. -/
namespace Routing.TreeAnchors

open Estimator

theorem legacy :
    trace .pressure 2 7 = [Slot.idle, Slot.idle, Slot.fail] ++ List.replicate 4 Slot.hit ∧
    trace (.tree 15) 2 7 = List.replicate 6 Slot.fail ++ [Slot.hit] := by
  exact ⟨pressure_trace 2 4 (by decide), tree_trace 2 1⟩

theorem retained :
    TreeExample.cost 7 ≤ 25 ∧ 25 < TreeExample.cost 8 :=
  TreeExample.crossing.2

/-- Cross multiplication, with pooled deliveries and all charged attempts. -/
theorem slow :
    1012 < 11890 ∧ 55617*1012 < 9650*11890 ∧
    11890+11068+82+353 = 23393 ∧ 1012+21828+0+553 = 23393 := by decide

theorem fast :
    11039 < 20456 ∧ 70211*11039 < 52846*20456 ∧
    11039+11993+361 = 23393 ∧ 20456+2514+423 = 23393 := by decide

/-- Two failures of the first packet, one later arrival and two paid reports. -/
theorem late :
    10+10+15 < 10+Sea.TreeSilence.blend 10 50 50 ∧
    2 + 2 + 1 + 2 = 7 := by decide

open TreeLag

theorem reports :
    80 * delivery 20 16 5 (2*(5*(20*20))) = 41*(8*20^5) ∧
    50 * delivery 20 16 5 (qNum 20 16 5) = 27*(8*20^5) ∧
    20 * delivery 20 16 5 (2*(20*(20*20))) = 11*(8*20^5) := by decide

end Routing.TreeAnchors
