import Sea.StrictForecast

/-!
# Costs of limited route changes

A policy may see all the truth up to just before each innovation.
Even with this information, matching the ACK minimum on drops can
force a change at every slot boundary of one positive-mass history.
The history consists of successive flips. No report delay is needed.
-/
namespace Forecast

/-- Link decisions along the branch with a flip at every opportunity. -/
def allFlips (p : Strategy) : Nat → Nat → History → List (Option Bool)
  | 0, _, _ => []
  | n+1, t, h => p t h :: allFlips p n (t+1) (step h true)

/-- Count changes between consecutive commands. An active policy has
only the two link identities available. The initial choice costs nothing. -/
def switches : List (Option Bool) → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: xs => (if x = y then 0 else 1) + switches (y :: xs)

theorem ack_switches (n t : Nat) (h : History) :
    switches (allFlips ack n t h) = n-1 := by
  induction n generalizing t h with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have recTail := ih (t+1) (step h true)
      rw [allFlips] at recTail
      have e : ack t h ≠ ack (t+1) (step h true) := by
        cases h with | mk b bs => cases b <;> simp [ack, step]
      rw [allFlips, allFlips, switches, if_neg e, recTail]
      omega

/-- A first deviation from the predictor after only flips is made
after only misses. It can still affect the objective whenever the
total number of opportunities exceeds the threshold. -/
theorem flips_strict (s f k : Nat) (hf : 0 < f) (hs : f < s) (p : Strategy)
    (n t : Nat) (h : History) (a : Nat) (live : k < a+n)
    (different : allFlips p n t h ≠ allFlips ack n t h) :
    best s f (overflow k) n a < value s f (overflow k) p n t h a := by
  induction n generalizing t h a with
  | zero => exact False.elim (different rfl)
  | succ n ih =>
    by_cases e : p t h = some h.now
    · have diff : allFlips p n (t+1) (step h true) ≠ allFlips ack n (t+1) (step h true) := by
        intro eq
        apply different
        rw [allFlips, allFlips, e, eq]
        rfl
      have m : miss (p t h) (step h true).now = 1 := by
        rw [e]
        cases h with | mk b bs => cases b <;> rfl
      apply child_strict s f k hf hs p n t h a true
      dsimp only
      rw [m]
      exact ih _ _ _ (by omega) diff
    · exact mistake_strict s f k hf hs p (n+1) t h a (by omega) live e

theorem budget_strict (s f k : Nat) (hf : 0 < f) (hs : f < s) (p : Strategy)
    (n t : Nat) (h : History) (a : Nat) (live : k < a+n)
    (limited : switches (allFlips p n t h) < n-1) :
    best s f (overflow k) n a < value s f (overflow k) p n t h a := by
  apply flips_strict s f k hf hs p n t h a live
  intro eq
  rw [eq, ack_switches] at limited
  omega

/-- Capacity k+1, n+1 physical slots. The first possible overflow
already gives strict improvement if the prefix cannot alternate. -/
theorem switch_drops (s f k n : Nat) (hf : 0 < f) (hs : f < s) (p : Strategy)
    (h : History) (live : k < n) (limited : switches (allFlips p n 1 h) < n-1) :
    queueMass s f n h ack (Routing.drops k) < queueMass s f n h p (Routing.drops k) := by
  unfold queueMass
  rw [drops_value, drops_value, ack_value]
  exact Nat.mul_lt_mul_of_pos_left
    (budget_strict s f k hf hs p n 1 h 0 (by omega) limited) (by omega)

theorem pooled_of_failures (s f n k : Nat) (hf : 0 < f) (hs : f ≤ s) (p : Strategy)
    (h : History) (failure : queueMass s f n h ack Routing.failures <
      queueMass s f n h p Routing.failures) : LowerCost s f n k h p := by
  have delivery : queueMass s f n h p (Routing.delivered k) ≤
      queueMass s f n h ack (Routing.delivered k) := by
    have hd : queueMass s f n h ack (Routing.drops k) ≤ queueMass s f n h p (Routing.drops k) :=
      drops_minimum s f k hs p n 1 h
    have ha := total_packets s f n k h ack
    have hp := total_packets s f n k h p
    omega
  unfold LowerCost
  rw [total_work, total_work, Nat.add_mul, Nat.add_mul,
    Nat.mul_comm (queueMass s f n h ack (Routing.delivered k))]
  exact Nat.add_lt_add_of_le_of_lt (Nat.le_refl _)
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right failure
       (total_positive s f n k (by omega) h p)) (Nat.mul_le_mul_left _ delivery))

/-- Pooled cost counts the last service too, so this criterion uses
n+1 decisions. As elsewhere strict cost improvement needs active attempts. -/
theorem switch_pooled (s f k n : Nat) (hf : 0 < f) (hs : f < s) (p : Strategy)
    (h : History) (act : Active p) (limited : switches (allFlips p (n+1) 1 h) < n) :
    LowerCost s f n k h p := by
  apply pooled_of_failures s f n k hf (Nat.le_of_lt hs)
  rw [total_failures s f n h ack ack_active, total_failures s f n h p act, ack_value]
  exact budget_strict s f 0 hf hs p (n+1) 1 h 0 (by omega) limited

/-- A hold at j keeps the command from j-1, irrespective of the slot
j-1 outcome. Change times can be placed arbitrarily in the calendar. -/
def Held (p : Strategy) (j : Nat) : Prop :=
  ∀ u b, p j (step u b) = p (j-1) u

def Follows (allow : Nat → Bool) (T : Nat) (p : Strategy) : Prop :=
  ∀ j, 2 ≤ j → j ≤ T → allow j = false → Held p j

theorem held_diff (p : Strategy) (n t j : Nat) (h : History) (early : t < j)
    (late : j < t+n) (held : Held p j) :
    allFlips p n t h ≠ allFlips ack n t h := by
  induction n generalizing t h with
  | zero => omega
  | succ n ih =>
    intro eq
    rw [allFlips, allFlips] at eq
    obtain ⟨first, tail⟩ := List.cons.inj eq
    by_cases next : j = t+1
    · subst j
      cases n with
      | zero => omega
      | succ n =>
        rw [allFlips, allFlips] at tail
        have second := (List.cons.inj tail).1
        rw [held h true, Nat.add_sub_cancel, first] at second
        cases h with | mk b bs => cases b <;> simp [ack, step] at second
    · exact ih (t+1) (step h true) (by omega) (by omega) tail

/-- A fixed hold anywhere before the final slot. -/
theorem hold_drops (s f k n : Nat) (hf : 0 < f) (hs : f < s) (p : Strategy)
    (h : History) (live : k < n) (j : Nat) (early : 2 ≤ j) (late : j ≤ n)
    (held : Held p j) :
    queueMass s f n h ack (Routing.drops k) < queueMass s f n h p (Routing.drops k) := by
  unfold queueMass
  rw [drops_value, drops_value, ack_value]
  exact Nat.mul_lt_mul_of_pos_left
    (flips_strict s f k hf hs p n 1 h 0 (by omega)
      (held_diff p n 1 j h early (by omega) held)) (by omega)

theorem hold_pooled (s f k n : Nat) (hf : 0 < f) (hs : f < s) (p : Strategy)
    (h : History) (act : Active p) (j : Nat) (early : 2 ≤ j) (late : j ≤ n+1)
    (held : Held p j) : LowerCost s f n k h p := by
  apply pooled_of_failures s f n k hf (Nat.le_of_lt hs)
  rw [total_failures s f n h ack ack_active, total_failures s f n h p act, ack_value]
  exact flips_strict s f 0 hf hs p (n+1) 1 h 0 (by omega)
    (held_diff p (n+1) 1 j h early (by omega) held)

/-- Follow the ACK rule for the n slots affecting admission. Repeat its
last action at slot n+1, even if the last ACK would change the route. -/
def freezeLast (n : Nat) : Strategy :=
  fun j u => if j = n+1 then some (prev u).now else some u.now

theorem freeze_follows (n : Nat) (allow : Nat → Bool)
    (free : ¬∃ j, 2 ≤ j ∧ j ≤ n ∧ allow j = false) :
    Follows allow (n+1) (freezeLast n) := by
  intro j early late no
  have last : j = n+1 := by
    by_cases e : j ≤ n
    · exact False.elim (free ⟨j, early, e, no⟩)
    omega
  subst j
  intro u b
  simp only [freezeLast, ↓reduceIte, Nat.add_sub_cancel, Nat.ne_of_lt (Nat.lt_succ_self n)]
  rfl

theorem freeze_drop_tie (s f k n : Nat) (h : History) :
    queueMass s f n h (freezeLast n) (Routing.drops k) =
      queueMass s f n h ack (Routing.drops k) := by
  have agree : ∀ j, 1 ≤ j → j < 1+n → ∀ u, freezeLast n j u = some u.now := by
    intro j _ _ u
    simp [freezeLast, show j ≠ n+1 by omega]
  unfold queueMass
  rw [drops_value, drops_value, ack_value, value_agree _ _ _ _ _ _ _ _ agree]

theorem no_overflow (s f k n : Nat) (h : History) (p : Strategy) (short : n ≤ k) :
    queueMass s f n h p (Routing.drops k) = 0 := by
  unfold queueMass
  rw [drops_value, below_capacity _ _ _ _ _ _ _ _ (by omega), Nat.mul_zero]

/-- Exact criterion for every policy respecting a fixed change calendar
to have strictly more drops. Idling is allowed. -/
theorem calendar_drops_iff (s f k n : Nat) (hf : 0 < f) (hs : f < s) (h : History)
    (allow : Nat → Bool) :
    (∀ p, Follows allow (n+1) p →
      queueMass s f n h ack (Routing.drops k) < queueMass s f n h p (Routing.drops k)) ↔
    k < n ∧ ∃ j, 2 ≤ j ∧ j ≤ n ∧ allow j = false := by
  constructor
  · intro strict
    constructor
    · by_cases short : n ≤ k
      · have e := strict (fun _ _ => some false) (fun _ _ _ _ _ _ => rfl)
        rw [no_overflow _ _ _ _ _ _ short] at e
        rw [no_overflow _ _ _ _ _ _ short] at e
        omega
      omega
    · apply Classical.byContradiction
      intro free
      have e := strict _ (freeze_follows n allow free)
      rw [freeze_drop_tie] at e
      omega
  · rintro ⟨live, j, early, late, no⟩ p obey
    exact hold_drops s f k n hf hs p h live j early late (obey j early (by omega) no)

theorem calendar_pooled_iff (s f k n : Nat) (hf : 0 < f) (hs : f < s) (h : History)
    (allow : Nat → Bool) :
    (∀ p, Active p → Follows allow (n+1) p → LowerCost s f n k h p) ↔
      ∃ j, 2 ≤ j ∧ j ≤ n+1 ∧ allow j = false := by
  constructor
  · intro strict
    apply Classical.byContradiction
    intro free
    have e := strict ack ack_active (fun j lo hi no => False.elim (free ⟨j, lo, hi, no⟩))
    exact Nat.lt_irrefl _ e
  · rintro ⟨j, early, late, no⟩ p act obey
    exact hold_pooled s f k n hf hs p h act j early late (obey j early late no)

/-- Actions in chronological order on the trajectory ending at w.
These are exactly the inputs to service in the definition of events. -/
def commands (p : Strategy) : Nat → Nat → History → List (Option Bool)
  | 0, _, _ => []
  | n+1, t, w => p t (rewind (n+1) w) :: commands p n (t+1) w

/-- The switch limit is hard, not an average over trajectories. -/
def Budget (B n : Nat) (h : History) (p : Strategy) : Prop :=
  ∀ w, rewind n w = h → switches (commands p n 1 w) ≤ B

def flipEnd : Nat → History → History
  | 0, h => h
  | n+1, h => flipEnd n (step h true)

theorem rewind_flipEnd (n : Nat) (h : History) : rewind n (flipEnd n h) = h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => rw [flipEnd, rewind_add n 1, ih]; rfl

theorem flip_commands (p : Strategy) (n t : Nat) (h : History) :
    commands p n t (flipEnd n h) = allFlips p n t h := by
  induction n generalizing t h with
  | zero => rfl
  | succ n ih => rw [commands, rewind_flipEnd, flipEnd, ih, allFlips]

theorem budget_flips (B n : Nat) (h : History) (p : Strategy) (cap : Budget B n h p) :
    switches (allFlips p n 1 h) ≤ B := by
  rw [← flip_commands]
  exact cap _ (rewind_flipEnd _ _)

theorem switches_bound (xs : List (Option Bool)) : switches xs ≤ xs.length - 1 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases xs with
    | nil => exact Nat.le_refl _
    | cons y ys =>
      rw [switches]
      simp only [List.length_cons] at *
      split <;> omega

theorem commands_length (p : Strategy) (n t : Nat) (w : History) :
    (commands p n t w).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [commands, List.length_cons, ih]

theorem ample (B n : Nat) (h : History) (p : Strategy) (free : n-1 ≤ B) :
    Budget B n h p := by
  intro w _
  apply Nat.le_trans (switches_bound _)
  rw [commands_length]
  exact free

theorem constant_switches (n t : Nat) (w : History) :
    switches (commands (fun _ _ => some false) n t w) = 0 := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have e := ih (t+1)
      rw [commands] at e
      rw [commands, commands, switches, e]
      rfl

/-- Sharp switch threshold on the first n decisions of n+1 slots.
The unconstrained final action does not enter any admission decision. -/
theorem budget_drops_iff (s f k n B : Nat) (hf : 0 < f) (hs : f < s) (h : History) :
    (∀ p, Budget B n h p →
      queueMass s f n h ack (Routing.drops k) < queueMass s f n h p (Routing.drops k)) ↔
    k < n ∧ B < n-1 := by
  constructor
  · intro strict
    constructor
    · by_cases short : n ≤ k
      · have cap : Budget B n h (fun _ _ => some false) := by
          intro w _
          rw [constant_switches]
          exact Nat.zero_le _
        have e := strict _ cap
        rw [no_overflow _ _ _ _ _ _ short, no_overflow _ _ _ _ _ _ short] at e
        omega
      omega
    · by_cases free : n-1 ≤ B
      · exact False.elim (Nat.lt_irrefl _ (strict ack (ample B n h ack free)))
      omega
  · rintro ⟨live, limited⟩ p cap
    exact switch_drops s f k n hf hs p h live (Nat.lt_of_le_of_lt (budget_flips B n h p cap) limited)

theorem budget_pooled_iff (s f k n B : Nat) (hf : 0 < f) (hs : f < s) (h : History) :
    (∀ p, Active p → Budget B (n+1) h p → LowerCost s f n k h p) ↔ B < n := by
  constructor
  · intro strict
    by_cases free : n ≤ B
    · exact False.elim (Nat.lt_irrefl _ (strict ack ack_active (ample B (n+1) h ack free)))
    omega
  · intro limited p act cap
    exact switch_pooled s f k n hf hs p h act
      (Nat.lt_of_le_of_lt (budget_flips B (n+1) h p cap) limited)

end Forecast
