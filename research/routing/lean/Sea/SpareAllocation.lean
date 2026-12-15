import Std

/-!
# Repair and allocation for the one-spare frontier

Clear rational denominators before taking maxima. W is the coefficient
unit. G/W and H/W are the all-dead and all-live probabilities, C/W is
the diagonal 1 - μa, V/W is μν and k = b - 1. Quantities such as the
target T, measured probabilities x and repaired probabilities y share
a second unit M. Write T = D + δ to avoid truncated subtraction.
-/

namespace Routing.SpareAllocation

/-- A single repaired row. The maximum is imposed after multiplication
by the positive diagonal. E bounds the scaled loss in every row of the
same mask. The allowance z is unchanged all along the recurrence. -/
theorem row {W G H C V k M D T δ E z x y u v : Nat}
    (steps : 0 < k) (positive : 0 < G) (room : V+G+H ≤ C)
    (target : T = D+δ) (small : W*T ≤ G*M)
    (budget : k*(W*δ)+E ≤ k*((G+H)*z))
    (old : x ≤ M) (prev : v ≤ M ∧ v ≤ u+z)
    (seen : k*(W*D+V*u) ≤ k*(C*x)+E)
    (update : C*y = max (C*x) (W*T+V*v)) :
    x ≤ y ∧ W*T+V*v ≤ C*y ∧ y ≤ M ∧ y ≤ x+z := by
  have cpos : 0 < C := by omega
  have hi := Nat.mul_le_mul_left C old
  have pv := Nat.mul_le_mul_left V prev.1
  have cap := Nat.mul_le_mul_right M room
  rw [Nat.add_mul, Nat.add_mul] at cap
  have close : W*T+V*v ≤ C*(x+z) := by
    have a := Nat.mul_le_mul_left (k*V) prev.2
    have b := Nat.mul_le_mul_left (k*z) room
    apply Nat.le_of_mul_le_mul_left _ steps
    rw [target]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc] at a b seen budget ⊢
    omega
  refine ⟨Nat.le_of_mul_le_mul_left ?_ cpos, ?_, Nat.le_of_mul_le_mul_left ?_ cpos,
    Nat.le_of_mul_le_mul_left ?_ cpos⟩
  · rw [update]
    exact Nat.le_max_left _ _
  · rw [update]
    exact Nat.le_max_right _ _
  · rw [update]
    exact Nat.max_le.mpr ⟨hi, by omega⟩
  · rw [update]
    exact Nat.max_le.mpr ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _), close⟩

/-- Repair any finite chain starting with y₀ = T. Only the one-sided
error at the initial row is needed. Every positive row dominates the
measured entry and satisfies the target inequality. -/
theorem repair {W G H k M D T δ E z n : Nat} {C V x y : Nat → Nat}
    (steps : 0 < k) (positive : 0 < G) (unit : G+H ≤ W)
    (target : T = D+δ) (small : W*T ≤ G*M)
    (budget : k*(W*δ)+E ≤ k*((G+H)*z))
    (start : D ≤ x 0) (init : y 0 = T)
    (rows : ∀ i, i < n → V i+G+H ≤ C i ∧ x (i+1) ≤ M ∧
      k*(W*D+V i*x i) ≤ k*(C i*x (i+1))+E ∧
      C i*y (i+1) = max (C i*x (i+1)) (W*T+V i*y i)) :
    (∀ i, i ≤ n → y i ≤ M ∧ y i ≤ x i+z) ∧
    (∀ i, i < n → x (i+1) ≤ y (i+1) ∧ W*T+V i*y i ≤ C i*y (i+1)) := by
  have wpos : 0 < W := by omega
  have base : T ≤ M := by
    have bound := Nat.mul_le_mul_right M (show G ≤ W by omega)
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans small bound) wpos
  have inc : δ ≤ z := by
    have bound := Nat.mul_le_mul_left k (Nat.mul_le_mul_right z unit)
    apply Nat.le_of_mul_le_mul_left _ wpos
    apply Nat.le_of_mul_le_mul_left _ steps
    omega
  have allRows (i : Nat) (hi : i ≤ n) : y i ≤ M ∧ y i ≤ x i+z := by
    induction i with
    | zero => omega
    | succ i ih =>
      obtain ⟨a,b,c,d⟩ := rows i hi
      exact (row steps positive a target small budget b (ih (by omega)) c d).2.2
  refine ⟨allRows, ?_⟩
  intro i hi
  obtain ⟨a,b,c,d⟩ := rows i hi
  have result := row steps positive a target small budget b (allRows i (by omega)) c d
  exact ⟨result.1, result.2.1⟩

/-- Finite weighted totals. A mask of weight zero is harmless. -/
def total (w x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total w x n + w n*x n

/-- Average the last row increases and the error equations using any
nonnegative mask weights. N is their sum. -/
theorem accumulate {k W G H δ n : Nat} {w x y z E : Nat → Nat}
    (each : ∀ i, i < n → y i ≤ x i+z i ∧ k*((G+H)*z i) ≤ k*(W*δ)+E i) :
    total w y n ≤ total w x n + total w z n ∧
    k*((G+H)*total w z n) ≤ k*(W*δ)*total w (fun _ => 1) n + total w E n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have old := ih (fun i hi => each i (by omega))
    have inc := Nat.mul_le_mul_left (w n) (each n (by omega)).1
    have budget := Nat.mul_le_mul_left (w n) (each n (by omega)).2
    simp only [total, Nat.mul_add, Nat.mul_one, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm] at old inc budget ⊢
    omega

/-- The mean increase can be paid from T-D. E is the sum of scaled
losses and Z the sum of the row error allowances with the same weights.
K/W = k h - 1. The proof only needs K ≤ k H. -/
theorem average {W G H k K D T δ X Y Z E N : Nat}
    (steps : 0 < k) (positive : 0 < G) (unit : G ≤ W)
    (coef : K ≤ k*H) (target : T = D+δ)
    (budget : k*((G+H)*Z) ≤ k*(W*δ)*N+E)
    (loss : E ≤ K*δ*N) (inc : Y ≤ X+Z) (base : G*X ≤ W*D*N) :
    G*Z ≤ W*δ*N ∧ G*Y ≤ W*T*N := by
  have paid : G*Z ≤ W*δ*N := by
    have a := Nat.mul_le_mul_left G budget
    have b := Nat.mul_le_mul_left G loss
    have c := Nat.mul_le_mul_right (δ*N) (Nat.mul_le_mul unit coef)
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos steps (show 0 < G+H by omega))
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm] at a b c ⊢
    omega
  have add := Nat.mul_le_mul_left G inc
  rw [Nat.mul_add] at add
  refine ⟨paid, ?_⟩
  rw [target, Nat.mul_add, Nat.add_mul]
  omega

private theorem interpolate {lo hi target : Nat} (a : lo ≤ target) (b : target ≤ hi) :
    ∃ u v : Nat, 0 < u+v ∧ u*lo+v*hi = (u+v)*target := by
  by_cases eq : lo = target
  · exact ⟨1,0,by decide, by simp [eq]⟩
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le b
  refine ⟨u,v,by omega,?_⟩
  rw [hu, hv]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem linear (w x : Nat → Nat) (n u v M : Nat) :
    total w (fun i => u*x i+v*M) n =
      u*total w x n + v*M*total w (fun _ => 1) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, ih, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc, Nat.mul_one, Nat.one_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Increase only the last coordinates until their weighted mean is
T/g. Use a common positive multiplier l, so even a fractional top-up
is exact. Raising a terminal coordinate preserves its lower bound. -/
theorem topUp {n G W M T : Nat} {w x : Nat → Nat}
    (under : G*total w x n ≤ W*T*total w (fun _ => 1) n)
    (small : W*T ≤ G*M) (cap : ∀ i, i < n → x i ≤ M) :
    ∃ l : Nat, 0 < l ∧ ∃ y : Nat → Nat,
      (∀ i, i < n → l*x i ≤ y i ∧ y i ≤ l*M) ∧
      G*total w y n = l*(W*T*total w (fun _ => 1) n) := by
  obtain ⟨u,v,pos,balance⟩ := interpolate under
    (Nat.mul_le_mul_right (total w (fun _ => 1) n) small)
  refine ⟨u+v,pos,fun i => u*x i+v*M,?_,?_⟩
  · intro i hi
    have a := Nat.mul_le_mul_left u (cap i hi)
    have b := Nat.mul_le_mul_left v (cap i hi)
    dsimp only
    rw [Nat.add_mul, Nat.add_mul]
    omega
  · rw [linear]
    simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using balance

/-- Combine the exact row allowances, their weighted average and
the final adjustment. The resulting terminal row has precisely the
prescribed mean and dominates every repaired terminal entry. -/
theorem adjust {W G H k K D T δ M n : Nat} {w x y z E : Nat → Nat}
    (steps : 0 < k) (positive : 0 < G) (unit : G ≤ W)
    (coef : K ≤ k*H) (target : T = D+δ) (small : W*T ≤ G*M)
    (each : ∀ i, i < n → y i ≤ x i+z i ∧ k*((G+H)*z i) = k*(W*δ)+E i)
    (cap : ∀ i, i < n → y i ≤ M)
    (loss : total w E n ≤ K*δ*total w (fun _ => 1) n)
    (base : G*total w x n ≤ W*D*total w (fun _ => 1) n) :
    ∃ l : Nat, 0 < l ∧ ∃ f : Nat → Nat,
      (∀ i, i < n → l*y i ≤ f i ∧ f i ≤ l*M) ∧
      G*total w f n = l*(W*T*total w (fun _ => 1) n) := by
  obtain ⟨inc, budget⟩ := accumulate
    (fun i hi => And.intro (each i hi).1 (Nat.le_of_eq (each i hi).2))
  have paid := average steps positive unit coef target budget loss inc base
  exact topUp paid.2 small cap

/-- For a fixed terminal value, the largest feasible prefixes are the
caps clipped at that terminal value. Each increase consumes at most the
corresponding cap difference. Conversely the latter bounds suffice. -/
theorem prefixes {n : Nat} {x cap : Nat → Nat}
    (start : cap 0 = 0) (ordered : ∀ i, i < n → cap i ≤ cap (i+1))
    (chain : ∀ i, i < n → x i ≤ x (i+1))
    (room : ∀ i, i ≤ n → x i ≤ cap i) :
    let z := fun i => min (cap i) (x n)
    z 0 = 0 ∧ z n = x n ∧ (∀ i, i ≤ n → x i ≤ z i) ∧
    ∀ i, i < n → z i ≤ z (i+1) ∧ cap i + (z (i+1)-z i) ≤ cap (i+1) := by
  have upper (i : Nat) (hi : i ≤ n) : x i ≤ x n := by
    clear ordered room
    induction n with
    | zero =>
      have h : i = 0 := by omega
      exact h ▸ Nat.le_refl _
    | succ n ih =>
      by_cases h : i = n+1
      · exact h ▸ Nat.le_refl _
      have lo := ih (fun j hj => chain j (by omega)) (by omega)
      exact Nat.le_trans lo (chain n (by omega))
  have last := room n (by omega)
  dsimp only
  refine ⟨by omega, by omega, fun i hi => Nat.le_min.mpr ⟨room i hi, upper i hi⟩, ?_⟩
  intro i hi
  have next := ordered i hi
  omega

/-- A sequence of valid independent increments respects every prefix
cap, even without an ordering assumption on the gains. -/
theorem increments {n : Nat} {x cap chunk : Nat → Nat}
    (start : x 0 ≤ cap 0)
    (steps : ∀ i, i < n → x (i+1) = x i+chunk i ∧ cap i+chunk i ≤ cap (i+1)) :
    x n ≤ cap n := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have old := ih (fun i hi => steps i (by omega))
    have next := steps n (by omega)
    omega

theorem dominates {n : Nat} {x y : Nat → Nat} (w : Nat → Nat)
    (more : ∀ i, i < n → x i ≤ y i) : total w x n ≤ total w y n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih fun i hi => more i (by omega))
      (Nat.mul_le_mul_left (w n) (more n (by omega)))

/-- Reprice the prefix objective using suffix sums of coefficients.
The boundary terms vanish for z₀ = 0 and gain n = 0. -/
theorem marginal {n : Nat} {z inc gain price : Nat → Nat}
    (steps : ∀ i, i < n → z (i+1) = z i + inc i ∧ gain i = price i + gain (i+1)) :
    total price (fun i => z (i+1)) n + gain n*z n =
      total gain inc n + gain 0*z 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have old := ih (fun i hi => steps i (by omega))
    obtain ⟨hz,hg⟩ := steps n (by omega)
    simp only [total, hz, hg, Nat.add_mul, Nat.mul_add] at old ⊢
    omega

/-- At a unit price p, a maximal gain chunk is full above the price,
empty below it and arbitrary at equality. The comparison permits ties. -/
theorem chunk {gain p X Y cap : Nat}
    (feasible : Y ≤ cap) (high : p < gain → X = cap) (low : gain < p → X = 0) :
    gain*Y + p*X ≤ gain*X + p*Y := by
  by_cases h : p < gain
  · rw [high h]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
    have pay := Nat.mul_le_mul_left d feasible
    rw [hd, Nat.add_mul, Nat.add_mul]
    omega
  by_cases l : gain < p
  · rw [low l, Nat.mul_zero, Nat.mul_zero]
    have pay := Nat.mul_le_mul_right Y (Nat.le_of_lt l)
    omega
  have eq : gain = p := by omega
  rw [eq, Nat.add_comm]
  exact Nat.le_refl _

/-- Sum the price inequality over an arbitrary finite collection of
chunks, including zero caps and partial chunks at a common price. -/
theorem priced {n p : Nat} {gain cap x y : Nat → Nat}
    (feasible : ∀ i, i < n → y i ≤ cap i)
    (fill : ∀ i, i < n → (p < gain i → x i = cap i) ∧ (gain i < p → x i = 0)) :
    total gain y n + p*total (fun _ => 1) x n ≤
      total gain x n + p*total (fun _ => 1) y n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have old := ih (fun i hi => feasible i (by omega)) (fun i hi => fill i (by omega))
    have full := fill n (by omega)
    have line := chunk (feasible n (by omega)) full.1 full.2
    simp only [total, Nat.one_mul, Nat.mul_add]
    omega

/-- Every feasible allocation clearing one price maximizes the gain
among all feasible rivals using no more total mass. -/
theorem allocation {n p : Nat} {gain cap x : Nat → Nat}
    (feasible : ∀ i, i < n → x i ≤ cap i)
    (fill : ∀ i, i < n → (p < gain i → x i = cap i) ∧ (gain i < p → x i = 0)) :
    (∀ i, i < n → x i ≤ cap i) ∧
    ∀ y : Nat → Nat, (∀ i, i < n → y i ≤ cap i) →
      total (fun _ => 1) y n ≤ total (fun _ => 1) x n → total gain y n ≤ total gain x n := by
  refine ⟨feasible,?_⟩
  intro y valid budget
  have upper := priced valid fill
  have lo := Nat.mul_le_mul_left p budget
  omega

end Routing.SpareAllocation
