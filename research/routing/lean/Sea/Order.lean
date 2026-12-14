import Sea.Markov

/-!
The volatility threshold for all buffer sizes. Prefix overflow is increasing
in the number of misses. After a hit the policies have identical transition
weights. After a miss their weights are exchanged. Comparing the two weighted
sums directly gives the order for every prefix and a strict inequality whenever
the horizon is long enough for an overflow.
-/

namespace Routing.Markov

/-- Conditional weighted overflow for a prefix preceded by `a` misses.
Here `k` is the number of spare spaces and `n + 1` is the prefix length. -/
def excess (p : Policy) (s f k n : Nat) (m : Bool) (a : Nat) : Nat :=
  tree p s f n m (fun xs => a + misses xs - k)

theorem excess_hit (p : Policy) (s f k n a : Nat) :
    excess p s f k (n + 1) false a =
      s * excess p s f k n false a + f * excess p s f k n true a := by
  cases p <;> rfl

theorem excess_ack_miss (s f k n a : Nat) :
    excess .ack s f k (n + 1) true a =
      s * excess .ack s f k n false (a + 1) + f * excess .ack s f k n true (a + 1) := by
  simp [excess, tree, outcome, misses, nextMiss, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem excess_fixed_miss (s f k n a : Nat) :
    excess .fixed s f k (n + 1) true a =
      s * excess .fixed s f k n true (a + 1) + f * excess .fixed s f k n false (a + 1) := by
  simp [excess, tree, outcome, misses, nextMiss, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- After the ACK policy observes the first outcome, later mismatches are
independent of that outcome. Its only effect is the first unit of overflow input. -/
theorem excess_ack_shift (s f k n a : Nat) :
    excess .ack s f k n true a = excess .ack s f k n false (a + 1) := by
  cases n with
  | zero => simp [excess, tree, outcome, misses]
  | succ n => rw [excess_ack_miss, excess_hit]

theorem excess_ack_inc (s f k n a : Nat) :
    excess .ack s f k n false a ≤ excess .ack s f k n false (a + 1) ∧
    (0 < f → k ≤ a + n →
      excess .ack s f k n false a < excess .ack s f k n false (a + 1)) := by
  induction n generalizing a with
  | zero =>
    simp only [excess, tree, outcome, Bool.false_eq_true, ↓reduceIte, misses]
    constructor
    · omega
    · intro _ hk
      omega
  | succ n ih =>
    rw [excess_hit, excess_hit, excess_ack_shift, excess_ack_shift]
    have hs := Nat.mul_le_mul_left s (ih a).1
    constructor
    · exact Nat.add_le_add hs (Nat.mul_le_mul_left f (ih (a + 1)).1)
    · intro hf hk
      exact Nat.add_lt_add_of_le_of_lt hs
        (Nat.mul_lt_mul_of_pos_left ((ih (a + 1)).2 hf (by omega)) hf)

theorem excess_ack_order (s f k n a : Nat) :
    excess .ack s f k n false a ≤ excess .ack s f k n true a ∧
    (0 < f → k ≤ a + n → excess .ack s f k n false a < excess .ack s f k n true a) := by
  rw [excess_ack_shift]
  exact excess_ack_inc s f k n a

private theorem exchange_le {lo hi a b : Nat} (hw : lo ≤ hi) (hx : a ≤ b) :
    hi * a + lo * b ≤ hi * b + lo * a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hw
  have h := Nat.mul_le_mul_left d hx
  simp only [Nat.add_mul]
  omega

private theorem exchange_lt {lo hi a b : Nat} (hw : lo < hi) (hx : a < b) :
    hi * a + lo * b < hi * b + lo * a := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hw)
  have h := Nat.mul_lt_mul_of_pos_left hx (show 0 < d by omega)
  rw [hd, Nat.add_mul, Nat.add_mul]
  omega

/-- Weak order without any restriction on the threshold or initial count. -/
theorem excess_order (s f k n : Nat) (m : Bool) (a : Nat) :
    (f ≤ s → excess .ack s f k n m a ≤ excess .fixed s f k n m a) ∧
    (s ≤ f → excess .fixed s f k n m a ≤ excess .ack s f k n m a) := by
  induction n generalizing m a with
  | zero => exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | succ n ih =>
    cases m with
    | false =>
      rw [excess_hit, excess_hit]
      constructor
      · intro h
        exact Nat.add_le_add (Nat.mul_le_mul_left s ((ih false a).1 h))
          (Nat.mul_le_mul_left f ((ih true a).1 h))
      · intro h
        exact Nat.add_le_add (Nat.mul_le_mul_left s ((ih false a).2 h))
          (Nat.mul_le_mul_left f ((ih true a).2 h))
    | true =>
      rw [excess_ack_miss, excess_fixed_miss]
      have h₀ := (excess_ack_order s f k n (a + 1)).1
      constructor
      · intro h
        exact Nat.le_trans (exchange_le h h₀)
          (Nat.add_le_add (Nat.mul_le_mul_left s ((ih true (a + 1)).1 h))
            (Nat.mul_le_mul_left f ((ih false (a + 1)).1 h)))
      · intro h
        apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left s ((ih true (a + 1)).2 h))
          (Nat.mul_le_mul_left f ((ih false (a + 1)).2 h)))
        simpa only [Nat.add_comm] using exchange_le h h₀

/-- When stays are more likely, the fixed policy can keep missing as long
as needed. Propagate strictness along that positive-weight branch. -/
theorem excess_ack_lt (s f k n a : Nat) (hw : f < s) (hk : k ≤ a + n + 1) :
    excess .ack s f k (n + 1) true a < excess .fixed s f k (n + 1) true a := by
  induction n generalizing a with
  | zero =>
    rw [excess_ack_miss, excess_fixed_miss]
    have hx : excess .ack s f k 0 false (a + 1) < excess .ack s f k 0 true (a + 1) := by
      simp [excess, tree, outcome, misses]
      omega
    exact exchange_lt hw hx
  | succ n ih =>
    rw [excess_ack_miss, excess_fixed_miss]
    have hx := (excess_ack_order s f k (n + 1) (a + 1)).1
    apply Nat.lt_of_le_of_lt (exchange_le (Nat.le_of_lt hw) hx)
    have ht := ih (a + 1) (by omega)
    have hh := (excess_order s f k (n + 1) false (a + 1)).1 (Nat.le_of_lt hw)
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ht (by omega))
      (Nat.mul_le_mul_left f hh)

/-- When flips are more likely, the ACK policy's all-flip continuation
has positive weight and reaches the overflow threshold. -/
theorem excess_fixed_lt (s f k n a : Nat) (hw : s < f) (hk : k ≤ a + n + 1) :
    excess .fixed s f k (n + 1) true a < excess .ack s f k (n + 1) true a := by
  rw [excess_ack_miss, excess_fixed_miss]
  have ht := (excess_order s f k n true (a + 1)).2 (Nat.le_of_lt hw)
  have hh := (excess_order s f k n false (a + 1)).2 (Nat.le_of_lt hw)
  apply Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left s ht) (Nat.mul_le_mul_left f hh))
  have hx := (excess_ack_order s f k n (a + 1)).2 (by omega) (by omega)
  simpa only [Nat.add_comm] using exchange_lt hw hx

theorem drops_excess (p : Policy) (s f k n : Nat) :
    total p s f (n + 1) (drops k) =
      (s + f) * (excess p s f k n false 0 + excess p s f k n true 0) := by
  rw [total_drops]
  simp only [total, excess, Nat.zero_add]

private theorem ordered {a b f s : Nat}
    (hl : f < s → a < b) (he : f = s → a = b) (hg : s < f → b < a) :
    SameOrder a b f s := by
  rcases Nat.lt_trichotomy f s with h | h | h
  · have ha := hl h
    constructor <;> constructor <;> intro <;> omega
  · have ha := he h
    constructor <;> constructor <;> intro <;> omega
  · have ha := hg h
    constructor <;> constructor <;> intro <;> omega

/-- With `n + 3` slots, spare capacity at most `n + 1` is exactly the regime
where overflow is possible. The strict ordering includes both endpoints. -/
theorem capacity_drops_order (s f n k : Nat) (hb : 0 < s + f) (hk : k ≤ n + 1) :
    SameOrder (total .ack s f (n + 2) (drops k))
              (total .fixed s f (n + 2) (drops k)) f s := by
  rw [drops_excess, drops_excess]
  have hh := excess_order s f k (n + 1) false 0
  have ht := excess_order s f k (n + 1) true 0
  apply ordered
  · intro h
    exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_of_le_of_lt
      (hh.1 (Nat.le_of_lt h)) (excess_ack_lt s f k n 0 h (by omega))) hb
  · intro h
    have h₀ := Nat.le_antisymm (hh.1 (by omega)) (hh.2 (by omega))
    have h₁ := Nat.le_antisymm (ht.1 (by omega)) (ht.2 (by omega))
    rw [h₀, h₁]
  · intro h
    exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_of_le_of_lt
      (hh.2 (Nat.le_of_lt h)) (excess_fixed_lt s f k n 0 h (by omega))) hb

theorem capacity_drops_weak (s f n k : Nat) :
    (f ≤ s → total .ack s f (n + 1) (drops k) ≤ total .fixed s f (n + 1) (drops k)) ∧
    (s ≤ f → total .fixed s f (n + 1) (drops k) ≤ total .ack s f (n + 1) (drops k)) := by
  rw [drops_excess, drops_excess]
  have hh := excess_order s f k n false 0
  have ht := excess_order s f k n true 0
  exact ⟨fun h => Nat.mul_le_mul_left _ (Nat.add_le_add (hh.1 h) (ht.1 h)),
    fun h => Nat.mul_le_mul_left _ (Nat.add_le_add (hh.2 h) (ht.2 h))⟩

private theorem ratio_lt {da db fa fb : Nat} (hd : db ≤ da) (hp : 0 < db) (hf : fa < fb) :
    (da + fa) * db < (db + fb) * da := by
  have h₁ := Nat.mul_lt_mul_of_pos_right hf hp
  have h₂ := Nat.mul_le_mul_left fb hd
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm db da]
  omega

/-- For pooled attempts per delivery, even weak ordering of losses suffices.
This applies to every positive capacity and every horizon of at least two slots. -/
theorem capacity_pooled_order (s f n k : Nat) (hb : 0 < s + f) :
    SameOrder
      (total .ack s f (n + 1) (attempts k) * total .fixed s f (n + 1) (delivered k))
      (total .fixed s f (n + 1) (attempts k) * total .ack s f (n + 1) (delivered k)) f s := by
  have hd := capacity_drops_weak s f n k
  have hf := failures_order s f n hb
  have ha := total_conservation .ack s f (n + 1) k
  have ht := total_conservation .fixed s f (n + 1) k
  rw [total_accounting, total_accounting]
  apply ordered
  · intro h
    have h₀ := hd.1 (Nat.le_of_lt h)
    exact ratio_lt (by omega) (total_delivered_pos .fixed _ _ _ _ hb) (hf.lt.mpr h)
  · intro h
    have h₀ := hd.1 (by omega)
    have h₁ := hd.2 (by omega)
    have he : total .ack s f (n + 1) (delivered k) =
        total .fixed s f (n + 1) (delivered k) := by omega
    rw [he, hf.eq.mpr h]
  · intro h
    have h₀ := hd.2 (Nat.le_of_lt h)
    exact ratio_lt (by omega) (total_delivered_pos .ack _ _ _ _ hb) (hf.gt.mpr h)

/-- Crossover at every feasible physical capacity K and every horizon L ≥ 3.
For each metric the ACK policy wins precisely when f < s, ties precisely at
equality and loses precisely when s < f. No endpoint probabilities are excluded. -/
theorem capacity_crossover (s f L K : Nat) (hb : 0 < s + f) (hL : 3 ≤ L)
    (hk : 0 < K) (hkl : K < L) :
    SameOrder (total .ack s f (L - 1) (drops (K - 1)))
              (total .fixed s f (L - 1) (drops (K - 1))) f s ∧
    SameOrder (total .ack s f (L - 1) failures)
              (total .fixed s f (L - 1) failures) f s ∧
    SameOrder
      (total .ack s f (L - 1) (attempts (K - 1)) * total .fixed s f (L - 1) (delivered (K - 1)))
      (total .fixed s f (L - 1) (attempts (K - 1)) * total .ack s f (L - 1) (delivered (K - 1)))
      f s := by
  obtain ⟨n, hn⟩ : ∃ n, L - 1 = n + 2 := ⟨L - 3, by omega⟩
  rw [hn]
  exact ⟨capacity_drops_order s f n (K - 1) hb (by omega),
    failures_order s f (n + 1) hb, capacity_pooled_order s f (n + 1) (K - 1) hb⟩

/-- Before the first transition, the policies agree on every observable. -/
theorem one_slot_eq (s f : Nat) (g : List Slot → Nat) :
    total .ack s f 0 g = total .fixed s f 0 g := rfl

/-- At length two the final admission sees only the common initial outcome. -/
theorem two_slot_drops_eq (s f k : Nat) :
    total .ack s f 1 (drops k) = total .fixed s f 1 (drops k) := by
  rw [total_drops, total_drops, one_slot_eq]

private theorem tree_zero (p : Policy) (s f n : Nat) (m : Bool) (g : List Slot → Nat)
    (hg : ∀ xs, xs.length = n + 1 → g xs = 0) : tree p s f n m g = 0 := by
  induction n generalizing m g with
  | zero => exact hg _ rfl
  | succ n ih =>
    have ht (b : Bool) : tree p s f n b (fun xs => g (outcome m :: xs)) = 0 :=
      ih _ _ (fun xs hx => hg _ (by simp [hx]))
    rw [tree, ht, ht, Nat.mul_zero, Nat.mul_zero]

/-- A buffer that can hold every arrival precludes losses under either policy. -/
theorem capacity_no_drops (p : Policy) (s f L K : Nat) (hL : 0 < L) (hkl : L ≤ K) :
    total p s f (L - 1) (drops (K - 1)) = 0 := by
  have hg (xs : List Slot) (hx : xs.length = L - 1 + 1) : drops (K - 1) xs = 0 := by
    have hm := delivery_lower_bound (K - 1) xs
    have hc := conservation (K - 1) xs
    omega
  unfold total
  rw [tree_zero _ _ _ _ _ _ hg, tree_zero _ _ _ _ _ _ hg]

end Routing.Markov
