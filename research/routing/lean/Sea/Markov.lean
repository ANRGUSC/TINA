import Sea.Capacity

/-!
A complementary pair of links has exactly one working link in each slot.
Both policies start on A, which is equally likely to work or fail. The
working link then stays with weight `s` and flips with weight `f`, independently
at every transition. For `0 < s + f` this represents the rational probability
`q = f / (s + f)`. All comparisons use integer weights to avoid rounding.

`total p s f n g` is the weighted sum of the observable `g` over schedules of
length `n + 1`. Divide by `2 * (s + f)^n` for the expectation. The pooled
attempts per delivery are the quotient of two totals for the same policy.
-/

namespace Routing.Markov

inductive Policy where
  | fixed
  | ack
  deriving DecidableEq, Repr

/-- A miss means that the chosen link differs from the working link. -/
def outcome (miss : Bool) : Slot := if miss then .fail else .hit

/-- A fixed choice toggles its mismatch on a flip. The ACK policy switches
after a miss, so its next mismatch is exactly the next flip. -/
def nextMiss (p : Policy) (miss flip : Bool) : Bool :=
  match p with
  | .fixed => miss ^^ flip
  | .ack => flip

/-- The controller sees its previous choice and the one-bit failure signal. -/
def nextChoice (p : Policy) (chosen miss : Bool) : Bool :=
  match p with
  | .fixed => chosen
  | .ack => if miss then !chosen else chosen

/-- The reduced mismatch chain agrees with the two-link dynamics for
either physical link and either controller choice. -/
theorem mismatch_step (p : Policy) (chosen working flip : Bool) :
    nextMiss p (chosen ^^ working) flip =
      (nextChoice p chosen (chosen ^^ working) ^^ (working ^^ flip)) := by
  cases p <;> cases chosen <;> cases working <;> cases flip <;> rfl

/-- Weighted enumeration conditioned on the first mismatch. Each branch
prepends the observed slot to the argument of the observable. -/
def tree (p : Policy) (s f : Nat) : Nat → Bool → (List Slot → Nat) → Nat
  | 0, m, g => g [outcome m]
  | n + 1, m, g =>
    s * tree p s f n (nextMiss p m false) (fun xs => g (outcome m :: xs)) +
    f * tree p s f n (nextMiss p m true) (fun xs => g (outcome m :: xs))

def total (p : Policy) (s f n : Nat) (g : List Slot → Nat) : Nat :=
  tree p s f n false g + tree p s f n true g

theorem tree_add (p : Policy) (s f n : Nat) (m : Bool) (g h : List Slot → Nat) :
    tree p s f n m (fun xs => g xs + h xs) = tree p s f n m g + tree p s f n m h := by
  induction n generalizing m g h with
  | zero => rfl
  | succ n ih =>
    simp only [tree]
    rw [ih _ (fun xs => g (outcome m :: xs)) (fun xs => h (outcome m :: xs)),
        ih _ (fun xs => g (outcome m :: xs)) (fun xs => h (outcome m :: xs))]
    simp only [Nat.mul_add]
    omega

theorem total_add (p : Policy) (s f n : Nat) (g h : List Slot → Nat) :
    total p s f n (fun xs => g xs + h xs) = total p s f n g + total p s f n h := by
  simp only [total, tree_add]
  omega

theorem tree_const (p : Policy) (s f n : Nat) (m : Bool) (c : Nat) :
    tree p s f n m (fun _ => c) = c * (s + f)^n := by
  induction n generalizing m with
  | zero => simp [tree]
  | succ n ih =>
    simp only [tree, ih, Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_assoc,
      Nat.mul_left_comm]

theorem total_mass (p : Policy) (s f n : Nat) :
    total p s f n (fun _ => 1) = 2 * (s + f)^n := by
  simp [total, tree_const, Nat.two_mul]

theorem tree_length (p : Policy) (s f n : Nat) (m : Bool) :
    tree p s f n m List.length = (n + 1) * (s + f)^n := by
  induction n generalizing m with
  | zero => simp [tree]
  | succ n ih =>
    simp only [tree, List.length_cons]
    rw [tree_add _ _ _ _ _ List.length (fun _ => 1),
        tree_add _ _ _ _ _ List.length (fun _ => 1)]
    simp only [ih, tree_const, Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_one,
      Nat.one_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm]

theorem total_length (p : Policy) (s f n : Nat) :
    total p s f n List.length = 2 * ((n + 1) * (s + f)^n) := by
  simp [total, tree_length, Nat.two_mul]

theorem tree_pos (p : Policy) (s f n : Nat) (m : Bool) (g : List Slot → Nat)
    (hb : 0 < s + f) (hg : ∀ xs, xs.length = n + 1 → 0 < g xs) :
    0 < tree p s f n m g := by
  induction n generalizing m g with
  | zero => exact hg _ rfl
  | succ n ih =>
    have h (b : Bool) : 0 < tree p s f n b (fun xs => g (outcome m :: xs)) :=
      ih _ _ (fun xs hx => hg _ (by simp [hx]))
    rw [tree]
    rcases Nat.eq_zero_or_pos s with hs | hs
    · have hf := Nat.mul_pos (show 0 < f by omega) (h (nextMiss p m true))
      omega
    · have hh := Nat.mul_pos hs (h (nextMiss p m false))
      omega

theorem total_delivered_pos (p : Policy) (s f n k : Nat) (hb : 0 < s + f) :
    0 < total p s f n (delivered k) := by
  unfold total
  apply Nat.add_pos_left
  exact tree_pos _ _ _ _ _ _ hb (fun xs hx => delivery_pos _ _ (by omega))

theorem total_conservation (p : Policy) (s f n k : Nat) :
    total p s f n (delivered k) + total p s f n (drops k) =
      2 * ((n + 1) * (s + f)^n) := by
  rw [← total_add]
  simp only [conservation, total_length]

theorem total_accounting (p : Policy) (s f n k : Nat) :
    total p s f n (attempts k) = total p s f n (delivered k) + total p s f n failures := by
  rw [← total_add]
  simp only [← accounting]


theorem tree_inc (p : Policy) (s f n : Nat) (m : Bool) (g : List Slot → Nat) :
    tree p s f n m (fun xs => g xs + 1) = tree p s f n m g + (s + f)^n := by
  rw [tree_add _ _ _ _ _ g (fun _ => 1), tree_const, Nat.one_mul]

/-- This model always attempts. There are no idle slots. -/
theorem tree_misses (p : Policy) (s f n : Nat) (m : Bool) :
    tree p s f n m misses = tree p s f n m failures := by
  induction n generalizing m with
  | zero => cases m <;> rfl
  | succ n ih =>
    cases m <;> simp [tree, outcome, misses, failures, tree_inc, ih]

theorem total_misses (p : Policy) (s f n : Nat) :
    total p s f n misses = total p s f n failures := by
  simp only [total, tree_misses]

/-- Uniform initialization and the symmetric transition keep the fixed
policy's expected failure count at half the number of slots. -/
theorem fixed_failures (s f n : Nat) :
    total .fixed s f n failures = (n + 1) * (s + f)^n := by
  induction n with
  | zero => simp [total, tree, failures, outcome]
  | succ n ih =>
    calc
      total .fixed s f (n + 1) failures =
          (s + f) * (total .fixed s f n failures + (s + f)^n) := by
        simp [total, tree, nextMiss, outcome, failures, tree_inc]
        simp only [Nat.mul_add, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = _ := by
        rw [ih]
        simp only [Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_one,
          Nat.one_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc,
          Nat.add_comm, Nat.add_left_comm]

theorem ack_first (s f n : Nat) :
    tree .ack s f n true failures = tree .ack s f n false failures + (s + f)^n := by
  cases n with
  | zero => simp [tree, outcome, failures]
  | succ n =>
    simp [tree, nextMiss, outcome, failures, tree_inc]
    simp only [Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.add_comm,
      Nat.add_assoc, Nat.add_left_comm]

theorem ack_later (s f n : Nat) :
    tree .ack s f (n + 1) false failures = (n + 1) * f * (s + f)^n := by
  induction n with
  | zero => simp [tree, nextMiss, outcome, failures]
  | succ n ih =>
    rw [tree]
    simp only [nextMiss, outcome, Bool.false_eq_true, ↓reduceIte, failures]
    rw [ack_first, ih]
    simp only [Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_one,
      Nat.one_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm]

/-- In `n + 2` slots the ACK policy has one fair initial outcome and
`n + 1` subsequent outcomes with failure probability `f / (s + f)`. -/
theorem ack_failures (s f n : Nat) :
    total .ack s f (n + 1) failures =
      (s + f)^(n + 1) + 2 * ((n + 1) * f * (s + f)^n) := by
  unfold total
  rw [ack_first, ack_later, Nat.two_mul]
  omega

/-- A signed gap encoded as an equality of nonnegative integers. -/
theorem failures_gap (s f n : Nat) :
    total .ack s f (n + 1) failures + s * ((n + 1) * (s + f)^n) =
    total .fixed s f (n + 1) failures + f * ((n + 1) * (s + f)^n) := by
  rw [ack_failures, fixed_failures, Nat.two_mul]
  simp only [Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_one,
    Nat.one_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm]

/-- If an observable ignores the final slot, summing out the final transition
multiplies its prefix total by exactly the transition mass. -/
theorem tree_omit_last (p : Policy) (s f n : Nat) (m : Bool) (g h : List Slot → Nat)
    (hg : ∀ xs x, g (xs ++ [x]) = h xs) :
    tree p s f (n + 1) m g = (s + f) * tree p s f n m h := by
  induction n generalizing m g h with
  | zero =>
    have hh (x : Slot) : g [outcome m, x] = h [outcome m] := hg [outcome m] x
    simp only [tree, hh, Nat.add_mul]
  | succ n ih =>
    have ht (b : Bool) :=
      ih b (fun xs => g (outcome m :: xs)) (fun xs => h (outcome m :: xs))
        (fun xs x => hg (outcome m :: xs) x)
    rw [tree, ht, ht, tree]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem total_drops (p : Policy) (s f n k : Nat) :
    total p s f (n + 1) (drops k) = (s + f) * total p s f n (fun xs => misses xs - k) := by
  unfold total
  rw [tree_omit_last _ _ _ _ _ _ _ (drops_last k), tree_omit_last _ _ _ _ _ _ _ (drops_last k),
    Nat.mul_add]

/-- Indicator that the schedule contains only hits. -/
def clean (xs : List Slot) : Nat := if misses xs = 0 then 1 else 0

theorem clean_hit (xs : List Slot) : clean (.hit :: xs) = clean xs := rfl
theorem clean_fail (xs : List Slot) : clean (.fail :: xs) = 0 := by simp [clean, misses]

theorem tree_clean_miss (p : Policy) (s f n : Nat) : tree p s f n true clean = 0 := by
  cases n <;> simp [tree, outcome, clean_fail, tree_const]

/-- Both policies stay on the initial link until a failure, so they have
exactly the same path mass for the event of zero failures. -/
theorem total_clean (p : Policy) (s f n : Nat) : total p s f n clean = s^n := by
  unfold total
  rw [tree_clean_miss, Nat.add_zero]
  induction n with
  | zero => simp [tree, outcome, clean, misses]
  | succ n ih =>
    cases p <;> simp [tree, outcome, clean_hit, nextMiss, tree_clean_miss, ih, Nat.pow_succ,
      Nat.mul_comm]

theorem total_excess (p : Policy) (s f n : Nat) :
    total p s f n (fun xs => misses xs - 1) + 2 * (s + f)^n =
      total p s f n failures + s^n := by
  have hx : (fun xs : List Slot => misses xs - 1 + 1) = (fun xs => misses xs + clean xs) := by
    funext xs
    unfold clean
    split <;> omega
  rw [← total_mass p, ← total_misses, ← total_clean p, ← total_add, ← total_add, hx]

/-- Physical capacity two. Dividing by the common mass gives
`E[drops_ack] - E[drops_fixed] = (n + 1) * (q - 1/2)` in `n + 3` slots. -/
theorem drops_gap (s f n : Nat) :
    total .ack s f (n + 2) (drops 1) + s * ((n + 1) * (s + f)^(n + 1)) =
    total .fixed s f (n + 2) (drops 1) + f * ((n + 1) * (s + f)^(n + 1)) := by
  have ha := total_excess .ack s f (n + 1)
  have hb := total_excess .fixed s f (n + 1)
  have hg := failures_gap s f n
  have he :
      total .ack s f (n + 1) (fun xs => misses xs - 1) + s * ((n + 1) * (s + f)^n) =
      total .fixed s f (n + 1) (fun xs => misses xs - 1) + f * ((n + 1) * (s + f)^n) := by
    omega
  rw [total_drops, total_drops]
  have hm := congrArg (fun z => (s + f) * z) he
  simpa only [Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm

/-- The first two quantities compare in the same direction as the last two. -/
structure SameOrder (a b f s : Nat) : Prop where
  lt : a < b ↔ f < s
  eq : a = b ↔ f = s
  gt : b < a ↔ s < f

private theorem sameOrder_of_cases {a b f s : Nat}
    (hl : f < s → a < b) (he : f = s → a = b) (hg : s < f → b < a) :
    SameOrder a b f s := by
  rcases Nat.lt_trichotomy f s with h | h | h
  · have ha := hl h
    constructor <;> constructor <;> intro <;> omega
  · have ha := he h
    constructor <;> constructor <;> intro <;> omega
  · have ha := hg h
    constructor <;> constructor <;> intro <;> omega

private theorem sameOrder_of_gap {a b f s c : Nat} (hc : 0 < c)
    (gap : a + s * c = b + f * c) : SameOrder a b f s := by
  apply sameOrder_of_cases
  · intro h
    have hm := Nat.mul_lt_mul_of_pos_right h hc
    omega
  · intro h
    subst s
    omega
  · intro h
    have hm := Nat.mul_lt_mul_of_pos_right h hc
    omega

/-- The failure threshold already holds at length two. -/
theorem failures_order (s f n : Nat) (hb : 0 < s + f) :
    SameOrder (total .ack s f (n + 1) failures) (total .fixed s f (n + 1) failures) f s :=
  sameOrder_of_gap (Nat.mul_pos (Nat.succ_pos n) (Nat.pow_pos hb)) (failures_gap s f n)

/-- At capacity two, drops distinguish volatility from length three onward. -/
theorem drops_order (s f n : Nat) (hb : 0 < s + f) :
    SameOrder (total .ack s f (n + 2) (drops 1)) (total .fixed s f (n + 2) (drops 1)) f s :=
  sameOrder_of_gap (Nat.mul_pos (Nat.succ_pos n) (Nat.pow_pos hb)) (drops_gap s f n)

private theorem pooled_less {da db fa fb : Nat} (hd : db < da) (hf : fa < fb) :
    (da + fa) * db < (db + fb) * da := by
  have h₁ := Nat.mul_le_mul_right db (Nat.le_of_lt hf)
  have h₂ := Nat.mul_lt_mul_of_pos_left hd (show 0 < fb by omega)
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm db da]
  omega

/-- Compare ratios of totals by cross multiplication. Both delivery
denominators are positive by `total_delivered_pos`. -/
theorem pooled_order (s f n : Nat) (hb : 0 < s + f) :
    SameOrder
      (total .ack s f (n + 2) (attempts 1) * total .fixed s f (n + 2) (delivered 1))
      (total .fixed s f (n + 2) (attempts 1) * total .ack s f (n + 2) (delivered 1)) f s := by
  have hd := drops_order s f n hb
  have hf := failures_order s f (n + 1) hb
  have ha := total_conservation .ack s f (n + 2) 1
  have ht := total_conservation .fixed s f (n + 2) 1
  rw [total_accounting, total_accounting]
  apply sameOrder_of_cases
  · intro h
    have h₁ := hd.lt.mpr h
    exact pooled_less (by omega) (hf.lt.mpr h)
  · intro h
    have h₁ := hd.eq.mpr h
    have he : total .ack s f (n + 2) (delivered 1) =
        total .fixed s f (n + 2) (delivered 1) := by omega
    rw [he, hf.eq.mpr h]
  · intro h
    have h₁ := hd.gt.mpr h
    exact pooled_less (by omega) (hf.gt.mpr h)

/-- For every horizon of at least three slots, all three comparisons favor
ACK precisely when `f < s` (equivalently `q < 1/2`), tie at equality and
favor the fixed policy precisely when `s < f`. The physical capacity is two. -/
theorem crossover (s f L : Nat) (hb : 0 < s + f) (hL : 3 ≤ L) :
    SameOrder (total .ack s f (L - 1) (drops 1))
              (total .fixed s f (L - 1) (drops 1)) f s ∧
    SameOrder (total .ack s f (L - 1) failures)
              (total .fixed s f (L - 1) failures) f s ∧
    SameOrder
      (total .ack s f (L - 1) (attempts 1) * total .fixed s f (L - 1) (delivered 1))
      (total .fixed s f (L - 1) (attempts 1) * total .ack s f (L - 1) (delivered 1)) f s := by
  obtain ⟨n, hn⟩ : ∃ n, L - 1 = n + 2 := ⟨L - 3, by omega⟩
  rw [hn]
  exact ⟨drops_order s f n hb, failures_order s f (n + 1) hb, pooled_order s f n hb⟩

end Routing.Markov
