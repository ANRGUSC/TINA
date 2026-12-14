import Sea.LineCycle
import Sea.LineCost
import Sea.LineSweep

/-! A finite, executable family. All inequalities are exact products,
with no rounded ratios. Attempts include failed outlet probes. -/
namespace Pressure.Line

variable {L : Nat}

theorem sweep_cost (hL : 2 ≤ L) :
    ∃ k j, Trace (net L) false (source hL) (B L) (E L) (L*L) k ∧
      Walk (net L) true (E L) (B L) j ∧
      k + j + Sweep.failed hL (L*L) = L*L*(L+1) := by
  obtain ⟨k,t⟩ := (Sweep.warm_burst hL).trace
  obtain ⟨j,w,_⟩ := run_steps_bound (Sweep.warm_recovery hL)
  exact ⟨k,j,t,w,by rw [burst_cost hL t w, Sweep.failed_eq hL (Nat.le_refl _), Nat.mul_succ]⟩

/-- One physical path gives an arbitrarily large factor simultaneously
for delivery count and attempts per delivery over complete warm periods. -/
theorem simultaneous (m : Nat) :
    ∃ (L : Nat) (hL : 2 ≤ L) (k j : Nat),
      let tree := Eager.period hL
      let attempts := k + j + Sweep.failed hL (L*L)
      Episode (net L) (source hL) (B L) (L*L) (E L) (B L) (L*L) (L*L) ∧
      Trace (net L) false (source hL) (B L) (E L) (L*L) k ∧
      Walk (net L) true (E L) (B L) j ∧
      0 < tree.delivered ∧ 0 < tree.lost ∧
      m * tree.delivered < L*L ∧
      m * attempts * tree.delivered < tree.attempts * (L*L) := by
  let L := 2*m+3
  have hL : 2 ≤ L := by omega
  obtain ⟨k,j,tr,walk,paid⟩ := sweep_cost hL
  have loss : 0 < (Eager.period hL).lost := by
    rw [Eager.period_eq]
    change 0 < L*L - 2*L
    exact Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  refine ⟨L,hL,k,j,period hL,tr,walk,(eager_cost hL).1,loss,?_⟩
  rw [paid]
  exact (count_ratios_iff hL m).mpr (by omega)

/-- Arithmetic instance with 32 queues. The pressure rule uses 960
more data transmissions to deliver 960 more packets. -/
theorem thirty_two :
    32*32 = 1024 ∧ 32*32*(32+1) = 33792 ∧
    (Eager.period (L:=32) (by decide)).attempts = 32832 ∧
    (Eager.period (L:=32) (by decide)).delivered = 64 ∧
    (Eager.period (L:=32) (by decide)).lost = 960 := by
  rw [Eager.period_eq]
  decide

end Pressure.Line
