import Sea.AgedGraph
import Sea.MatchTests

/-!
Finite comparison on two sources, three fair relays and three slots
per epoch. Inputs are expected counts cleared to a common mass M.
The probabilistic reductions giving these counts are stated separately.
-/

namespace Routing.Spare
set_option exponentiation.threshold 20000

/-- Exact retention bracket for age 19000 and redraw chance 1/65536. -/
theorem retention :
    47 * 65536^19000 < 64 * (65535^19000 : Nat) ∧
    4 * (65535^19000 : Nat) < 3 * 65536^19000 := by decide

/-- Frozen-block lower bound on queue deliveries. A full test costs
seven slots and each redraw can spoil a block of 512 three-slot epochs. -/
theorem blocks {E H M Q N R : Nat}
    (count : 512*N ≤ E+512*M) (draws : 65536*R ≤ E)
    (service : 11*H ≤ 8*(Q + 14*N + 3072*R)) :
    704*H ≤ 512*Q + 38*E + 7168*M := by omega

/-- A feasible held witness, with startup and two changes charged. -/
theorem feasible {E H M A : Nat} (length : H=3*E)
    (size : 268435456*M ≤ E) (mass : 0 < M)
    (witness : 653*65536*H ≤ 512*65536*A + 1024*(65536*M+2*E)) :
    5*H < 4*A := by omega

/-- The same queue policy both delivers more and spends fewer attempts
per delivery than any eligible held policy. The floor applies to both. -/
theorem both {E H M Q T Y W J U X err : Nat}
    (length : H=3*E) (size : 268435456*M ≤ E) (mass : 0 < M)
    (queue : 704*H ≤ 512*Q + 38*E + 7168*M)
    (attempts : 2*T ≤ 4*Q + 3*H)
    (floor : 5*H ≤ 4*Y) (capacity : 32*Y ≤ 41*H + 32*X)
    (live : 8*U ≤ 7*(Y+J)) (blocked : Y ≤ U+X)
    (price : 3*Y+J ≤ W+err)
    (fill : 65536*X ≤ 3*(E+65536*M))
    (bias : 65536*err ≤ 6*H + 18*65536^2*M) :
    5*H < 4*Q ∧ Y < Q ∧ 8*T < 25*Q ∧ 25*Y < 8*W ∧ T*Y < W*Q := by
  have h := AgedGraph.premium (L := 1) (S := 2) (T := W) (E := err) live blocked (by omega)
  have q : 8*T < 25*Q := by omega
  have w : 25*Y < 8*W := by omega
  refine ⟨by omega, by omega, q, w, ?_⟩
  have a := Nat.mul_lt_mul_of_pos_right q (show 0 < Y by omega)
  have b := Nat.mul_lt_mul_of_pos_right w (show 0 < Q by omega)
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm Q Y] at a
  rw [Nat.mul_assoc, Nat.mul_assoc] at b
  omega

end Routing.Spare
