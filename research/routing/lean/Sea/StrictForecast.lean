import Sea.Forecast
import Sea.Capacity

/-!
# When a hidden previous state forces strictly more drops

A decision sees at most the history *before* its slot's innovation.
The true initial link is known. There is one arrival and one service
opportunity per slot. The final service does not affect drops.

An always-active sender can reconstruct the previous link from its
previous action and the success bit. Its greedy predictor is optimal
for every nondecreasing penalty on the number of missed opportunities.
For a buffer of capacity k+1, strict improvement over a blind decision
needs enough slots for overflow to matter even after one possible hit.
-/

namespace Forecast

/-- Slot indices run forward from any chosen origin. -/
abbrev Strategy := Nat → History → Option Bool

def ack : Strategy := fun _ h => some h.now

def Increasing (g : Nat → Nat) : Prop := ∀ a, g a ≤ g (a+1)

/-- Accumulate a penalty on misses. The output is chosen before the
innovation. The strategy may use the entire prior history. -/
def value (s f : Nat) (g : Nat → Nat) (p : Strategy) :
    Nat → Nat → History → Nat → Nat
  | 0, _, _, a => g a
  | n+1, t, h, a =>
    s * value s f g p n (t+1) (step h false) (a + miss (p t h) h.now) +
    f * value s f g p n (t+1) (step h true) (a + miss (p t h) (!h.now))

/-- A stay gives a hit and a flip gives a miss. -/
def best (s f : Nat) (g : Nat → Nat) : Nat → Nat → Nat
  | 0, a => g a
  | n+1, a => s * best s f g n a + f * best s f g n (a+1)

theorem ack_value (s f : Nat) (g : Nat → Nat) (n t : Nat) (h : History) (a : Nat) :
    value s f g ack n t h a = best s f g n a := by
  induction n generalizing t h a with
  | zero => rfl
  | succ n ih =>
    rw [value, ih, ih, best]
    cases h with | mk b bs => cases b <;> rfl

theorem best_increasing (s f : Nat) (g : Nat → Nat) (hg : Increasing g) (n : Nat) :
    Increasing (best s f g n) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    intro a
    rw [best, best]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (Nat.mul_le_mul_left _ (ih _))

theorem switch_le (s f x y : Nat) (hs : f ≤ s) (xy : x ≤ y) :
    s*x + f*y ≤ s*y + f*x := by
  have hx : (s-f)*x + f*x = s*x := by rw [← Nat.add_mul, Nat.sub_add_cancel hs]
  have hy : (s-f)*y + f*y = s*y := by rw [← Nat.add_mul, Nat.sub_add_cancel hs]
  have := Nat.mul_le_mul_left (s-f) xy
  omega

theorem switch_lt (s f x y : Nat) (hs : f < s) (xy : x < y) :
    s*x + f*y < s*y + f*x := by
  have hx : (s-f)*x + f*x = s*x := by rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hs)]
  have hy : (s-f)*y + f*y = s*y := by rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hs)]
  have := Nat.mul_lt_mul_of_pos_left xy (show 0 < s-f by omega)
  omega

/-- Compare the first action with the predictor, granting optimal
continuations after either outcome. -/
theorem one_step_le (s f a : Nat) (hs : f ≤ s) (u : Nat → Nat) (hu : u a ≤ u (a+1))
    (x : Option Bool) (b : Bool) :
    s * u a + f * u (a+1) ≤
      s * u (a + miss x b) + f * u (a + miss x (!b)) := by
  cases x with
  | none => exact Nat.add_le_add (Nat.mul_le_mul_left s hu) (Nat.le_refl _)
  | some c =>
    cases c <;> cases b <;> first | exact Nat.le_refl _ | exact switch_le s f _ _ hs hu

theorem one_step_lt (s f a : Nat) (hs : f < s) (u : Nat → Nat) (hu : u a < u (a+1))
    (x : Option Bool) (b : Bool) (bad : x ≠ some b) :
    s * u a + f * u (a+1) <
      s * u (a + miss x b) + f * u (a + miss x (!b)) := by
  cases x with
  | none =>
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hu (by omega)) (Nat.le_refl _)
  | some c =>
    cases c <;> cases b <;> first | contradiction | exact switch_lt s f _ _ hs hu

/-- No adaptive policy, including any idling policy, improves the
distribution of misses for any nondecreasing terminal penalty. -/
theorem bellman_lower (s f : Nat) (hs : f ≤ s) (g : Nat → Nat) (hg : Increasing g)
    (p : Strategy) (n t : Nat) (h : History) (a : Nat) :
    best s f g n a ≤ value s f g p n t h a := by
  induction n generalizing t h a with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [best, value]
    exact Nat.le_trans (one_step_le s f a hs _ (best_increasing s f g hg n a) (p t h) h.now)
      (Nat.add_le_add (Nat.mul_le_mul_left s (ih _ _ _)) (Nat.mul_le_mul_left f (ih _ _ _)))

def overflow (k a : Nat) : Nat := a - k

theorem overflow_increasing (k : Nat) : Increasing (overflow k) := by
  intro a
  unfold overflow
  omega

/-- An additional miss matters whenever the all-flips continuation
can reach the drop threshold. That continuation has positive mass. -/
theorem marginal_strict (s f k n a : Nat) (hf : 0 < f) (room : k ≤ a+n) :
    best s f (overflow k) n a < best s f (overflow k) n (a+1) := by
  induction n generalizing a with
  | zero => simp only [best, overflow]; omega
  | succ n ih =>
    rw [best, best]
    exact Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul_left _ (best_increasing s f _ (overflow_increasing k) n a))
      (Nat.mul_lt_mul_of_pos_left (ih _ (by omega)) hf)

theorem mistake_strict (s f k : Nat) (hf : 0 < f) (hs : f < s) (p : Strategy)
    (n t : Nat) (h : History) (a : Nat) (hn : 0 < n) (live : k < a+n)
    (bad : p t h ≠ some h.now) :
    best s f (overflow k) n a < value s f (overflow k) p n t h a := by
  cases n with
  | zero => omega
  | succ n =>
    rw [best, value]
    have lower := bellman_lower s f (Nat.le_of_lt hs) _ (overflow_increasing k) p n (t+1)
    exact Nat.lt_of_lt_of_le
      (one_step_lt s f a hs _ (marginal_strict s f k n a hf (by omega)) (p t h) h.now bad)
      (Nat.add_le_add (Nat.mul_le_mul_left s (lower _ _)) (Nat.mul_le_mul_left f (lower _ _)))

/-- A strict loss at either child survives averaging over the parent. -/
theorem child_strict (s f k : Nat) (hf : 0 < f) (hs : f < s) (p : Strategy)
    (n t : Nat) (h : History) (a : Nat) (b : Bool)
    (strict : let m := a + miss (p t h) (step h b).now
              best s f (overflow k) n m <
                value s f (overflow k) p n (t+1) (step h b) m) :
    best s f (overflow k) (n+1) a < value s f (overflow k) p (n+1) t h a := by
  rw [best, value]
  have lower := bellman_lower s f (Nat.le_of_lt hs) _ (overflow_increasing k) p n (t+1)
  apply Nat.lt_of_le_of_lt (one_step_le s f a (Nat.le_of_lt hs) _
    (best_increasing s f _ (overflow_increasing k) n a) (p t h) h.now)
  cases b
  · exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left strict (by omega))
      (Nat.mul_le_mul_left f (lower _ _))
  · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left s (lower _ _))
      (Nat.mul_lt_mul_of_pos_left strict hf)

/-- The two possible identities following one step are distinct. -/
theorem foil (h : History) (x : Option Bool) : ∃ b, x ≠ some (step h b).now := by
  by_cases e : x = some h.now
  · refine ⟨true, ?_⟩
    rw [e]
    cases h with | mk c bs => cases c <;> simp [step]
  · exact ⟨false, e⟩

/-- A decision at j cannot distinguish the two children of any
history up to j-2. This permits full access to everything earlier. -/
def BlindAt (p : Strategy) (j : Nat) : Prop :=
  ∀ h, p j (step h false) = p j (step h true)

theorem wrong_child (p : Strategy) (j : Nat) (blind : BlindAt p j) (h : History) :
    ∃ b, p j (step h b) ≠ some (step h b).now := by
  obtain ⟨b, hb⟩ := foil h (p j (step h false))
  refine ⟨b, ?_⟩
  cases b
  · exact hb
  · rw [← blind h]
    exact hb

/-- Up to the parent of the hidden pair, follow only misses. At least one
child then has the wrong next action. The one possible hit at the split
costs exactly one slot in the sufficient horizon. -/
theorem blind_strict (s f k : Nat) (hf : 0 < f) (hs : f < s) (p : Strategy)
    (n t j : Nat) (h : History) (a : Nat) (early : t < j) (late : j < t+n)
    (live : k+1 < a+n) (blind : BlindAt p j) :
    best s f (overflow k) n a < value s f (overflow k) p n t h a := by
  induction n generalizing t h a with
  | zero => omega
  | succ n ih =>
    by_cases first : j = t+1
    · subst j
      obtain ⟨b, bad⟩ := wrong_child p _ blind h
      apply child_strict s f k hf hs p n t h a b
      exact mistake_strict s f k hf hs p n (t+1) (step h b) _ (by omega) (by omega) bad
    · obtain ⟨b, bad⟩ := foil h (p t h)
      apply child_strict s f k hf hs p n t h a b
      have m : miss (p t h) (step h b).now = 1 := by simp [miss, bad]
      dsimp only
      rw [m]
      exact ih _ _ _ (by omega) (by omega) (by omega)

/-- Physical queue event for the chosen link. -/
def service (x : Option Bool) (b : Bool) : Routing.Slot :=
  match x with
  | none => .idle
  | some c => if c = b then .hit else .fail

theorem service_misses (x : Option Bool) (b : Bool) (xs : List Routing.Slot) :
    Routing.misses (service x b :: xs) = miss x b + Routing.misses xs := by
  cases x with
  | none => simp [service, miss, Routing.misses, Nat.add_comm]
  | some c =>
    by_cases e : c = b <;> simp [service, miss, Routing.misses, e, Nat.add_comm]

/-- Reconstruct actual queue events from the complete history. -/
def events (p : Strategy) : Nat → Nat → History → List Routing.Slot
  | 0, _, _ => []
  | n+1, t, w =>
    service (p t (rewind (n+1) w)) (rewind n w).now :: events p n (t+1) w

theorem events_last (p : Strategy) (n t : Nat) (w : History) :
    events p (n+1) t w = events p n t (prev w) ++ [service (p (t+n) (prev w)) w.now] := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [events, ih, events, List.cons_append,
      show t+1+n = t+(n+1) by omega]
    rfl

/-- The Bellman recursion uses exactly the physical transition weights. -/
theorem events_value (s f : Nat) (g : Nat → Nat) (p : Strategy) (n t : Nat)
    (h : History) (a : Nat) :
    tree s f n h (fun w => g (a + Routing.misses (events p n t w))) =
      value s f g p n t h a := by
  induction n generalizing t h a with
  | zero => rfl
  | succ n ih =>
    have child (b : Bool) :
        tree s f n (step h b) (fun w => g (a + Routing.misses (events p (n+1) t w))) =
          value s f g p n (t+1) (step h b) (a + miss (p t h) (step h b).now) := by
      rw [← ih]
      apply tree_congr
      intro w hw
      rw [events, service_misses, rewind_add n 1, hw, ← Nat.add_assoc]
      rfl
    rw [tree, value, child, child]
    rfl

/-- The last service follows the last admission. Integrating out that
service multiplies the prefix value by a single transition mass. -/
theorem drops_value (s f k : Nat) (p : Strategy) (n t : Nat) (h : History) :
    tree s f (n+1) h (fun w => Routing.drops k (events p (n+1) t w)) =
      (s+f) * value s f (overflow k) p n t h 0 := by
  rw [← events_value]
  have e := tree_omit s f n 1 h (fun w => Routing.misses (events p n t w) - k)
  simp only [Nat.pow_one, rewind, Nat.zero_add] at e
  simp only [events_last p n, Routing.drops_last, overflow, Nat.zero_add]
  exact e

theorem drops_minimum (s f k : Nat) (hs : f ≤ s) (p : Strategy)
    (n t : Nat) (h : History) :
    tree s f (n+1) h (fun w => Routing.drops k (events ack (n+1) t w)) ≤
      tree s f (n+1) h (fun w => Routing.drops k (events p (n+1) t w)) := by
  rw [drops_value, drops_value, ack_value]
  exact Nat.mul_le_mul_left _ (bellman_lower s f hs _ (overflow_increasing k) p n t h 0)

/-- Capacity k+1. Among n+1 physical slots, any one blind decision
numbered 2 through n forces strictly more drops for n ≥ k+2. -/
theorem drops_strict (s f k : Nat) (hf : 0 < f) (hs : f < s) (p : Strategy)
    (n j : Nat) (h : History) (early : 2 ≤ j) (late : j ≤ n)
    (long : k+2 ≤ n) (blind : BlindAt p j) :
    tree s f (n+1) h (fun w => Routing.drops k (events ack (n+1) 1 w)) <
      tree s f (n+1) h (fun w => Routing.drops k (events p (n+1) 1 w)) := by
  rw [drops_value, drops_value, ack_value]
  exact Nat.mul_lt_mul_of_pos_left
    (blind_strict s f k hf hs p n 1 j h 0 early (by omega) (by omega) blind) (by omega)

/-- A controller whose observable at slot j omits even one innovation of
the *pre-slot* history cannot distinguish the two possible predecessors. -/
theorem blind_of_sealed {α : Type} (p : Strategy) (j d : Nat)
    (obs : History → α) (choose : α → Option Bool)
    (action : ∀ h, p j h = choose (obs h)) (safe : Sealed (d+1) obs) :
    BlindAt p j := by
  intro h
  rw [action, action, safe (step h false) (step h true) rfl]

theorem miss_le_one (x : Option Bool) (b : Bool) : miss x b ≤ 1 := by
  unfold miss
  split <;> omega

/-- Too few remaining opportunities for any overflow. -/
theorem below_capacity (s f k : Nat) (p : Strategy) (n t : Nat) (h : History)
    (a : Nat) (short : a+n ≤ k) :
    value s f (overflow k) p n t h a = 0 := by
  induction n generalizing t h a with
  | zero => simp only [value, overflow]; omega
  | succ n ih =>
    have h0 := miss_le_one (p t h) h.now
    have h1 := miss_le_one (p t h) (!h.now)
    rw [value, ih _ _ _ (by omega), ih _ _ _ (by omega), Nat.mul_zero, Nat.mul_zero]

/-- If overflow requires every remaining opportunity to miss, only
the action on the all-flips path can influence the answer. -/
theorem edge_value (s f k : Nat) (p : Strategy) (n t : Nat) (h : History)
    (a : Nat) (edge : a+n = k+1) (start : p t h = some h.now)
    (follows : ∀ j u, p j u = some u.now → p (j+1) (step u true) = some (step u true).now) :
    value s f (overflow k) p n t h a = f^n := by
  induction n generalizing t h a with
  | zero => simp only [value, overflow, Nat.pow_zero]; omega
  | succ n ih =>
    have good : miss (p t h) h.now = 0 := by simp [start, miss]
    have bad : miss (p t h) (!h.now) = 1 := by
      rw [start]
      cases h with | mk b bs => cases b <;> rfl
    rw [value, good, bad, Nat.add_zero, below_capacity _ _ _ _ _ _ _ _ (by omega),
      ih _ _ _ (by omega) (follows t h start), Nat.mul_zero, Nat.zero_add,
      Nat.pow_succ, Nat.mul_comm]

def alternate (b : Bool) : Nat → Bool
  | 0 => !b
  | t+1 => !alternate b t

/-- Fix the initial working link b, then follow a precomputed sequence
b, !b, b, ... from slot one without looking at any subsequent history. -/
def script (b : Bool) : Strategy := fun t _ => some (alternate b t)

theorem script_blind (b : Bool) (j : Nat) : BlindAt (script b) j := fun _ => rfl

theorem script_edge (s f k : Nat) (h : History) :
    value s f (overflow k) (script h.now) (k+1) 1 h 0 = f^(k+1) := by
  apply edge_value _ _ _ _ _ _ _ _ (by omega)
  · simp [script, alternate]
  · intro j u eq
    simp only [script, Option.some.injEq] at eq
    simp only [script, alternate, eq, step, ↓reduceIte]

/-- The strict threshold cannot move down by one slot. In k+2
physical slots an entirely precommitted plan can tie the ACK minimum.
Both drop masses equal (s+f) f^(k+1). -/
theorem drops_boundary (s f k : Nat) (h : History) :
    tree s f (k+2) h (fun w => Routing.drops k (events (script h.now) (k+2) 1 w)) =
      (s+f) * f^(k+1) ∧
    tree s f (k+2) h (fun w => Routing.drops k (events ack (k+2) 1 w)) =
      (s+f) * f^(k+1) := by
  rw [drops_value, drops_value, script_edge,
    edge_value s f k ack (k+1) 1 h 0 (by omega) rfl (fun _ _ _ => rfl)]
  exact ⟨rfl, rfl⟩

/-- lag j counts extra missing innovations at slot j, beyond the
unavailable current one. The queueMass age is 1 + lag j. -/
def Admissible (lag : Nat → Nat) (p : Strategy) : Prop :=
  ∀ j, Sealed (lag j) (p j)

theorem admissible_blind (lag : Nat → Nat) (p : Strategy) (ok : Admissible lag p)
    (j : Nat) (old : 0 < lag j) : BlindAt p j := by
  intro h
  apply ok j
  cases e : lag j with
  | zero => omega
  | succ d => rfl

/-- The policy can match the predictor on a whole interval of slots. -/
theorem value_agree (s f : Nat) (g : Nat → Nat) (p : Strategy)
    (n t : Nat) (h : History) (a : Nat)
    (agree : ∀ j, t ≤ j → j < t+n → ∀ u, p j u = some u.now) :
    value s f g p n t h a = best s f g n a := by
  induction n generalizing t h a with
  | zero => rfl
  | succ n ih =>
    have rest : ∀ j, t+1 ≤ j → j < t+1+n → ∀ u, p j u = some u.now :=
      fun j _ _ => agree j (by omega) (by omega)
    rw [value, ih _ _ _ rest, ih _ _ _ rest, agree t (by omega) (by omega), best]
    cases h with | mk b bs => cases b <;> rfl

/-- The initial sign may be fixed before the run. Decisions after n
have no influence on the drops in n+1 slots. -/
def imitate (b : Bool) (n : Nat) : Strategy :=
  fun j u => if 2 ≤ j ∧ j ≤ n then some u.now else some b

theorem imitate_prefix (s f : Nat) (g : Nat → Nat) (m n : Nat) (h : History)
    (bound : n ≤ m) :
    value s f g (imitate h.now m) n 1 h 0 = best s f g n 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    have rest : ∀ j, 2 ≤ j → j < 2+n → ∀ u, imitate h.now m j u = some u.now := by
      intro j low high u
      simp [imitate, low, show j ≤ m by omega]
    rw [value, value_agree _ _ _ _ _ _ _ _ rest, value_agree _ _ _ _ _ _ _ _ rest, best]
    cases h with | mk b bs => cases b <;> rfl

theorem imitate_value (s f : Nat) (g : Nat → Nat) (n : Nat) (h : History) :
    value s f g (imitate h.now n) n 1 h 0 = best s f g n 0 :=
  imitate_prefix s f g n n h (Nat.le_refl n)

theorem imitate_admissible (b : Bool) (n : Nat) (lag : Nat → Nat)
    (none : ¬∃ j, 2 ≤ j ∧ j ≤ n ∧ 0 < lag j) : Admissible lag (imitate b n) := by
  intro j u v eq
  by_cases range : 2 ≤ j ∧ j ≤ n
  · have fresh : lag j = 0 := by
      by_cases old : 0 < lag j
      · exact False.elim (none ⟨j, range.1, range.2, old⟩)
      omega
    rw [fresh, rewind, rewind] at eq
    rw [eq]
  · simp only [imitate, if_neg range]

/-- Sharp test for a strict gap against every controller with the stated
information cutoffs. The buffer holds k+1 packets. There are n+1 arrivals.
Even an arbitrary history-dependent pattern of actions is allowed under
the fixed lag profile. The known initial identity may be hard-coded. -/
theorem profile_strict_iff (s f k n : Nat) (hf : 0 < f) (hs : f < s) (h : History)
    (lag : Nat → Nat) :
    (∀ p : Strategy, Admissible lag p →
      tree s f (n+1) h (fun w => Routing.drops k (events ack (n+1) 1 w)) <
      tree s f (n+1) h (fun w => Routing.drops k (events p (n+1) 1 w))) ↔
    k+2 ≤ n ∧ ∃ j, 2 ≤ j ∧ j ≤ n ∧ 0 < lag j := by
  constructor
  · intro strict
    constructor
    · have worse := strict (script h.now) (fun _ _ _ _ => rfl)
      by_cases short : n ≤ k
      · rw [drops_value, drops_value, below_capacity _ _ _ _ _ _ _ _ (by omega),
          below_capacity _ _ _ _ _ _ _ _ (by omega)] at worse
        omega
      by_cases edge : n = k+1
      · subst n
        have pair := drops_boundary s f k h
        rw [pair.1, pair.2] at worse
        omega
      omega
    · apply Classical.byContradiction
      intro none
      have worse := strict _ (imitate_admissible h.now n lag none)
      rw [drops_value, drops_value, ack_value, imitate_value] at worse
      omega
  · rintro ⟨long, j, early, late, old⟩ p ok
    exact drops_strict s f k hf hs p n j h early late long (admissible_blind lag p ok j old)

/-- Always attempt one of the two links, including on the last slot. -/
def Active (p : Strategy) : Prop := ∀ j h, p j h ≠ none

theorem ack_active : Active ack := fun _ _ => by simp [ack]

theorem imitate_active (b : Bool) (n : Nat) : Active (imitate b n) := by
  intro j h
  unfold imitate
  split <;> simp

theorem active_failures (p : Strategy) (act : Active p) (n t : Nat) (w : History) :
    Routing.failures (events p n t w) = Routing.misses (events p n t w) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [events]
    cases e : p t (rewind (n+1) w) with
    | none => exact False.elim (act t _ e)
    | some b =>
      simp only [service]
      split <;> simp only [Routing.failures, Routing.misses, ih]

theorem events_length (p : Strategy) (n t : Nat) (w : History) :
    (events p n t w).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [events, List.length_cons, ih]

/-- All physical slots, including the last one. -/
def queueMass (s f n : Nat) (h : History) (p : Strategy)
    (stat : List Routing.Slot → Nat) : Nat :=
  tree s f (n+1) h (fun w => stat (events p (n+1) 1 w))

theorem total_positive (s f n k : Nat) (pos : 0 < s+f) (h : History) (p : Strategy) :
    0 < queueMass s f n h p (Routing.delivered k) := by
  have ht : 0 < tree s f (n+1) h (fun _ => 1) := by
    rw [tree_mass]
    exact Nat.pow_pos pos
  apply Nat.lt_of_lt_of_le ht
  apply tree_mono
  intro w
  exact Routing.delivery_pos k _ (by rw [events_length]; omega)

theorem total_packets (s f n k : Nat) (h : History) (p : Strategy) :
    queueMass s f n h p (Routing.delivered k) + queueMass s f n h p (Routing.drops k) =
      (s+f)^(n+1) * (n+1) := by
  unfold queueMass
  rw [← tree_add]
  simp only [Routing.conservation, events_length, tree_const]

theorem total_work (s f n k : Nat) (h : History) (p : Strategy) :
    queueMass s f n h p (Routing.attempts k) =
      queueMass s f n h p (Routing.delivered k) + queueMass s f n h p Routing.failures := by
  unfold queueMass
  rw [← tree_add]
  simp only [← Routing.accounting]

theorem total_failures (s f n : Nat) (h : History) (p : Strategy) (act : Active p) :
    queueMass s f n h p Routing.failures = value s f (overflow 0) p (n+1) 1 h 0 := by
  rw [← events_value]
  simp only [queueMass, active_failures p act, overflow, Nat.zero_add, Nat.sub_zero]

/-- Pooled attempts divided by pooled deliveries. The positive
denominators are certified by total_positive when s+f is positive. -/
def LowerCost (s f n k : Nat) (h : History) (p : Strategy) : Prop :=
  queueMass s f n h ack (Routing.attempts k) * queueMass s f n h p (Routing.delivered k) <
    queueMass s f n h p (Routing.attempts k) * queueMass s f n h ack (Routing.delivered k)

/-- With all slots charged, one blind action already forces more
failed transmissions. It may be the last action, when drops are fixed. -/
theorem failures_strict (s f n : Nat) (hf : 0 < f) (hs : f < s)
    (h : History) (p : Strategy) (act : Active p) (j : Nat)
    (early : 2 ≤ j) (late : j ≤ n+1) (blind : BlindAt p j) :
    queueMass s f n h ack Routing.failures < queueMass s f n h p Routing.failures := by
  rw [total_failures s f n h ack ack_active, total_failures s f n h p act, ack_value]
  exact blind_strict s f 0 hf hs p (n+1) 1 j h 0 early (by omega) (by omega) blind

theorem pooled_strict (s f n k : Nat) (hf : 0 < f) (hs : f < s)
    (h : History) (p : Strategy) (act : Active p) (j : Nat)
    (early : 2 ≤ j) (late : j ≤ n+1) (blind : BlindAt p j) :
    LowerCost s f n k h p := by
  have failure := failures_strict s f n hf hs h p act j early late blind
  have delivery : queueMass s f n h p (Routing.delivered k) ≤ queueMass s f n h ack (Routing.delivered k) := by
    have hd : queueMass s f n h ack (Routing.drops k) ≤ queueMass s f n h p (Routing.drops k) :=
      drops_minimum s f k (Nat.le_of_lt hs) p n 1 h
    have ha := total_packets s f n k h ack
    have hp := total_packets s f n k h p
    omega
  unfold LowerCost
  rw [total_work, total_work, Nat.add_mul, Nat.add_mul,
    Nat.mul_comm (queueMass s f n h ack (Routing.delivered k))]
  exact Nat.add_lt_add_of_le_of_lt (Nat.le_refl _)
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right failure
       (total_positive s f n k (by omega) h p)) (Nat.mul_le_mul_left _ delivery))

theorem imitate_tie (s f n k : Nat) (h : History) :
    ¬LowerCost s f n k h (imitate h.now (n+1)) := by
  have d : queueMass s f n h (imitate h.now (n+1)) (Routing.drops k) =
      queueMass s f n h ack (Routing.drops k) := by
    unfold queueMass
    rw [drops_value, drops_value, ack_value, imitate_prefix s f _ (n+1) n h (by omega)]
  have y : queueMass s f n h (imitate h.now (n+1)) (Routing.delivered k) =
      queueMass s f n h ack (Routing.delivered k) := by
    have ha := total_packets s f n k h ack
    have hp := total_packets s f n k h (imitate h.now (n+1))
    omega
  unfold LowerCost
  rw [total_work, total_work, y, total_failures s f n h ack ack_active,
    total_failures s f n h _ (imitate_active _ _), ack_value, imitate_value]
  exact Nat.lt_irrefl _

/-- Exact pooled-cost criterion for age profiles with mandatory attempts.
Unlike strict improvement on drops, there is no capacity threshold. -/
theorem profile_pooled_iff (s f k n : Nat) (hf : 0 < f) (hs : f < s) (h : History)
    (lag : Nat → Nat) :
    (∀ p : Strategy, Active p → Admissible lag p → LowerCost s f n k h p) ↔
      ∃ j, 2 ≤ j ∧ j ≤ n+1 ∧ 0 < lag j := by
  constructor
  · intro strict
    apply Classical.byContradiction
    intro none
    exact imitate_tie s f n k h
      (strict _ (imitate_active _ _) (imitate_admissible _ _ lag none))
  · rintro ⟨j, early, late, old⟩ p act ok
    exact pooled_strict s f n k hf hs h p act j early late (admissible_blind lag p ok j old)

end Forecast
