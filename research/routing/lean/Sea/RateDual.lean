import Sea.Decision

/-!
# Supporting lines for an expected delivery floor

Use a common scale for mean deliveries, mean attempts and the target.
A private seed chooses a deterministic program independently of traffic.
Its integer weights need not sum to one. All inequalities are cleared
of denominators before subtraction, so no sign is lost to truncation.
-/

namespace Routing.RateDual

open Decision

structure Price where
  den : Nat
  rate : Nat
  extra : Nat
  goal : Nat
  den_pos : 0 < den
  goal_pos : 0 < goal

variable {W : Type} (p : Price)

/-- A lower bound on attempts minus (rate + extra) / den times deliveries. -/
abbrev Support (n y t : Nat) : Prop :=
  (p.rate + p.extra) * y ≤ p.den * t + p.extra * (n * p.goal)

abbrev Tight (n y t : Nat) : Prop :=
  (p.rate + p.extra) * y = p.den * t + p.extra * (n * p.goal)

abbrev Attains (n y t : Nat) : Prop :=
  0 < n ∧ n * p.goal ≤ y ∧ 0 < y ∧ p.rate * y = p.den * t

/-- The constant on the supporting line is multiplied by the whole seed mass. -/
theorem mix (P : Law W) (Y T : W → Nat)
    (h : ∀ w, P.live w → Support p 1 (Y w) (T w)) :
    Support p P.mass (P.total Y) (P.total T) := by
  have z := P.total_le (fun w hw => h w hw)
  rw [Law.total_add, ← Law.scale, ← Law.scale, Law.total_const] at z
  simpa only [Nat.one_mul, Nat.mul_left_comm P.mass p.extra] using z

theorem mix_tight (P : Law W) (Y T : W → Nat)
    (h : ∀ w, P.live w → Tight p 1 (Y w) (T w)) :
    Tight p P.mass (P.total Y) (P.total T) := by
  have z := P.total_congr (fun w hw => h w hw)
  rw [Law.total_add, ← Law.scale, ← Law.scale, Law.total_const] at z
  simpa only [Nat.one_mul, Nat.mul_left_comm P.mass p.extra] using z

/-- A strict ceiling for every deterministic program rules out every mixture. -/
theorem infeasible (P : Law W) (Y : W → Nat) (mass : 0 < P.mass)
    (h : ∀ w, P.live w → Y w < p.goal) : P.total Y < P.mass * p.goal := by
  have z := P.total_le (f := fun w => Y w + 1) (g := fun _ => p.goal)
    (fun w hw => h w hw)
  rw [Law.total_add, Law.total_const, Law.total_const, Nat.mul_one] at z
  omega

theorem lower {n y t : Nat} (s : Support p n y t) (mass : 0 < n)
    (ok : n * p.goal ≤ y) : 0 < y ∧ p.rate * y ≤ p.den * t := by
  have z := Nat.mul_le_mul_left p.extra ok
  rw [Support, Nat.add_mul] at s
  exact ⟨Nat.lt_of_lt_of_le (Nat.mul_pos mass p.goal_pos) ok, by omega⟩

theorem pooled (P : Law W) (Y T : W → Nat)
    (h : ∀ w, P.live w → Support p 1 (Y w) (T w))
    (mass : 0 < P.mass) (ok : P.mass * p.goal ≤ P.total Y) :
    0 < P.total Y ∧ p.rate * P.total Y ≤ p.den * P.total T :=
  lower p (mix p P Y T h) mass ok

/-- Equality forces the supporting slope to equal the ratio at a slack floor. -/
theorem equality {n y t : Nat} (s : Support p n y t) (mass : 0 < n)
    (ok : n * p.goal ≤ y) :
    Attains p n y t ↔ Tight p n y t ∧ (p.extra = 0 ∨ n * p.goal = y) := by
  have positive := (lower p s mass ok).1
  have z := Nat.mul_le_mul_left p.extra ok
  simp only [Attains, Tight, Support, Nat.add_mul] at s ⊢
  constructor
  · rintro ⟨_, _, _, eq⟩
    refine ⟨by omega, ?_⟩
    rcases Nat.eq_zero_or_pos p.extra with h | h
    · exact Or.inl h
    · exact Or.inr (Nat.eq_of_mul_eq_mul_left h (by omega))
  · rintro ⟨eq, h | h⟩
    · rw [h, Nat.zero_mul, Nat.zero_mul] at eq
      exact ⟨mass, ok, positive, by omega⟩
    · rw [h] at eq
      exact ⟨mass, ok, positive, by omega⟩

/-- Compare an attaining policy against any feasible mixture by cross-products. -/
theorem optimal {n y t : Nat} (a : Attains p n y t)
    (P : Law W) (Y T : W → Nat)
    (h : ∀ w, P.live w → Support p 1 (Y w) (T w))
    (mass : 0 < P.mass) (ok : P.mass * p.goal ≤ P.total Y) :
    0 < y ∧ 0 < P.total Y ∧ t * P.total Y ≤ P.total T * y := by
  obtain ⟨pos, bound⟩ := pooled p P Y T h mass ok
  refine ⟨a.2.2.1, pos, Nat.le_of_mul_le_mul_left ?_ p.den_pos⟩
  rw [← Nat.mul_assoc, ← a.2.2.2, Nat.mul_assoc, Nat.mul_comm y,
    ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right y bound

/-- True chooses the higher-delivery endpoint. Zero weights are allowed. -/
def coin (lo hi : Nat) : Law Bool :=
  ⟨[false, true], fun b => if b then p.goal - lo else hi - p.goal⟩

def pick (lo hi : Nat) (b : Bool) : Nat := if b then hi else lo

theorem coin_mass {lo hi : Nat} (l : lo ≤ p.goal) (r : p.goal ≤ hi) :
    (coin p lo hi).mass = hi - lo := by
  simp [coin, Law.mass, Law.total]
  omega

theorem coin_floor {lo hi : Nat} (l : lo ≤ p.goal) (r : p.goal ≤ hi) :
    (coin p lo hi).total (pick lo hi) = (coin p lo hi).mass * p.goal := by
  rw [coin_mass p l r]
  simp only [coin, Law.total, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, pick, Bool.false_eq_true, if_false, if_true, Nat.add_zero,
    Nat.sub_mul]
  have a := Nat.mul_le_mul_right lo r
  have b := Nat.mul_le_mul_right hi l
  have c := Nat.mul_le_mul_right p.goal (Nat.le_trans l r)
  rw [Nat.mul_comm p.goal lo, Nat.mul_comm p.goal hi, Nat.mul_comm lo hi] at *
  omega

/-- Tight endpoints straddling the floor give an optimal initial lottery. -/
theorem two_point {lo hi u v : Nat} (lt : lo < hi)
    (l : lo ≤ p.goal) (r : p.goal ≤ hi)
    (left : Tight p 1 lo u) (right : Tight p 1 hi v) :
    let C := coin p lo hi
    Attains p C.mass (C.total (pick lo hi)) (C.total (pick u v)) := by
  have mass : 0 < (coin p lo hi).mass := by rw [coin_mass p l r]; omega
  have eq := coin_floor p l r
  have tight := mix_tight p (coin p lo hi) (pick lo hi) (pick u v) (by
    intro b _
    cases b
    · exact left
    · exact right)
  exact (equality p (Nat.le_of_eq tight) mass (Nat.le_of_eq eq.symm)).mpr
    ⟨tight, Or.inr eq.symm⟩

end Routing.RateDual
