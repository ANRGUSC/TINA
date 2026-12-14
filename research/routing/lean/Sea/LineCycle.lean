import Sea.Cycles
import Sea.LineGrade
import Sea.LineReady

namespace Pressure.Line
variable {L n d a : Nat}

theorem peak_cert (hL : 2 ≤ L) : Peak (net L) (source hL) (E L) :=
  ⟨E_valid L,E_stable L,E_full hL,E_least hL⟩

theorem base_cert (L : Nat) : Base (net L) (B L) :=
  ⟨B_valid L,B_stable L,B_greatest⟩

theorem line_residue (L : Nat) : residue (E L) (B L) = B L :=
  meet_of_ge (B_le_E L)

theorem line_service (L : Nat) : service (net L) (E L) (B L) = L*L := by
  rw [service,line_residue,mass_gap,Nat.add_sub_cancel_left]

theorem warm_counts (hL : 2 ≤ L) {y z}
    (t : Episode (net L) (source hL) (B L) n y z a d) :
    a = min n (L * L) ∧ (y = E L ↔ L * L ≤ n) ∧ z = B L ∧ d = a := by
  have t' : Episode (net L) (source hL) (residue (E L) (B L)) n y z a d := by
    rw [line_residue]; exact t
  simpa only [line_service,line_residue] using t'.warm (peak_cert hL) (base_cert L)

theorem prime (hL : 2 ≤ L) :
    Episode (net L) (source hL) bot (mass (net L) (E L)) (E L) (B L)
      (mass (net L) (E L)) (L * L) := by
  obtain ⟨y,z,a,d,t⟩ := episode_exists (net L) (source hL) (bot_le _) (mass (net L) (E L))
  obtain ⟨hy,hz,ha,hd⟩ := t.cold (peak_cert hL) (base_cert L) (Nat.le_refl _)
  rw [line_residue] at hz
  rw [line_service] at hd
  subst_vars
  exact t

theorem period (hL : 2 ≤ L) :
    Episode (net L) (source hL) (B L) (L*L) (E L) (B L) (L*L) (L*L) := by
  obtain ⟨y,z,a,d,t⟩ := episode_exists (net L) (source hL) (B_valid L) (L*L)
  obtain ⟨ha,hy,hz,hd⟩ := warm_counts hL t
  have yy := hy.mpr (Nat.le_refl _)
  rw [Nat.min_self] at ha
  subst_vars
  exact t

theorem cost_witness (hL : 2 ≤ L) :
    ∃ k j, Trace (net L) false (source hL) (B L) (E L) (L*L) k ∧
      Walk (net L) true (E L) (B L) j ∧ k+j=L*L*L := by
  obtain ⟨k,t⟩ := (period hL).burst.fill.trace
  obtain ⟨j,w,_⟩ := run_steps_bound (period hL).recovery
  exact ⟨k,j,t,w,burst_cost hL t w⟩

/-- Whenever a warm prefix is settled, its terminal queue is eligible to
retry. This covers every offer in a schedule that settles between offers. -/
theorem retry_ready (hL : 2 ≤ L) {y}
    (t : Burst (net L) (source hL) (B L) n y a) (hn : 0 < n) :
    1 < y (last hL) := by
  have vx := B_valid L
  have sx := (B_stable L).internal
  have ha := ((peak_cert hL).burst vx sx t).1
  rw [room,join_of_le (B_le_E L),mass_gap,Nat.add_sub_cancel_left] at ha
  have pos : 0 < L*L := Nat.mul_pos (by omega) (by omega)
  have total := t.fill.mass_eq
  exact outlet_ready hL (t.fill.valid vx) t.rested (by omega)

end Pressure.Line
