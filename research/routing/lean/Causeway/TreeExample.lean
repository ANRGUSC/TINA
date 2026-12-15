import Sea.TreeSilence

/-! Only the retained data window and the local positivity test are needed here. -/
namespace Routing.TreeExample

open Sea.TreeSilence

def cost (n : Nat) := (run 5 1 n fresh).cost

/-- Second anchor. The alternative costs 10, and a strict improvement of
more than 15 tenths is required. The change takes effect next turn. -/
theorem crossing :
    (List.range 9).map cost = [10,10,10,10,10,14,18,23,28] ∧
    cost 7 ≤ 10 + 15 ∧ 10 + 15 < cost 8 := by decide

theorem clean_block : cost 15 = 76 ∧ cost 16 = 84 := by decide

/-- Even a change to persistent success cannot help without a new observation.
The update on a hypothetical next transmission is completely arbitrary. -/
theorem silent_exit (c : Counter) (hc : 10 ≤ c.cost)
    (hs : c.hits ≤ c.tried) (hv : c.hits = 0 ∨ c.tried < 5)
    (step : Counter → Bool → Counter) (turns : List (Nat × Bool))
    (hk : ∀ t ∈ turns, t.1 ≤ 16) :
    opportunities 2 step (run 5 1 20 c) turns = 0 := by
  have h := shutdown 5 1 16 2 16 c (by decide) hc hs hv (by decide) 16 (Nat.le_refl _)
  exact no_more 16 2 step _ h turns hk

/-- Twenty cannot be shortened for arbitrary incoming windows. -/
theorem tight_window :
    let c : Counter := ⟨10,1,1⟩
    2 * (run 5 1 19 c).cost < 10*16 ∧ 10*16 ≤ 2 * (run 5 1 20 c).cost := by decide

end Routing.TreeExample
