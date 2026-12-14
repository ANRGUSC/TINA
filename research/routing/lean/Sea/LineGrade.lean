import Sea.Graded
import Sea.Line

/-! On a line, a packet added at the first queue has L moves left. -/
namespace Pressure.Line

variable {L a k j : Nat} {q r : Q (Fin L)}

theorem graded (L : Nat) : Graded (net L) (B L) := by
  constructor
  · intro u v h e
    have adj : u.val + 1 = v.val := e.1
    unfold B
    omega
  · intro u h e
    have final : u.val + 1 = L := e.1
    unfold B
    omega

theorem source_grade (hL : 2 ≤ L) : B L (source hL) = L := by
  simp [B, source]

theorem line_recovery_cost (hL : 2 ≤ L)
    (fill : Trace (net L) false (source hL) q r a k)
    (recovery : Walk (net L) true r q j) : k + j = a * L := by
  rw [recovery_cost (graded L) fill recovery, source_grade]

theorem burst_cost (hL : 2 ≤ L)
    (fill : Trace (net L) false (source hL) (B L) (E L) (L * L) k)
    (recovery : Walk (net L) true (E L) (B L) j) :
    k + j = L * L * L :=
  line_recovery_cost hL fill recovery

end Pressure.Line
