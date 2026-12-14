import Sea.Line
import Sea.Energy

namespace Pressure.Line

variable {L : Nat}

/-- Any stable blocked phase with positive excess over the warm baseline
must have a packet eligible for a failed last-link attempt. -/
theorem outlet_ready (hL : 2 ≤ L) {q : Q (Fin L)} (valid : Below q (net L).cap)
    (st : Stable (net L) false q) (extra : mass (net L) (B L) < mass (net L) q) :
    1 < q (last hL) := by
  apply Nat.lt_of_not_ge
  intro low
  have live : Stable (net L) true q := by
    intro _ step
    cases step with
    | hop e space gate => exact st _ (.hop e space gate)
    | @out u h _ port gate =>
      obtain ⟨endpt, gap⟩ := port
      have eq : u = last hL := Fin.ext (by simp only [last]; omega)
      rw [eq, gap] at gate
      omega
  exact Nat.not_le_of_lt extra (mass_mono (net L) (B_greatest valid live))

end Pressure.Line
