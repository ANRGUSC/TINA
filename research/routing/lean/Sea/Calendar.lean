import Sea.StrictForecast

/-!
# Exact optimum at first possible overflow, with a reconfiguration calendar

A calendar says at which slots the route can be chosen anew. A port is
selected every slot. Even full knowledge of the previous state cannot
beat an advance script on this boundary. Each forced continuation increases
the probability of the unique all-miss trajectory by a factor s/f.
-/

namespace Forecast.Calendar

abbrev Plan := Nat → History → Bool

def run (p : Plan) : Strategy := fun t h => some (p t h)

/-- If a slot is locked, use the previous port regardless of the innovation. -/
def Honors (c : Nat → Bool) (p : Plan) : Prop :=
  ∀ t h b, c (t+1) = false → p (t+1) (step h b) = p t h

/-- Number of free choices starting at t, including the initial choice. -/
def count (c : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, t => (if c t then 1 else 0) + count c n (t+1)

def cost (s f : Nat) (c : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, t => (if c t then f else s) * cost s f c n (t+1)

theorem count_le (c : Nat → Bool) (n t : Nat) : count c n t ≤ n := by
  induction n generalizing t with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [count]
    have := ih (t+1)
    split <;> omega

theorem closed (s f : Nat) (c : Nat → Bool) (n t : Nat) :
    cost s f c n t = f ^ count c n t * s ^ (n - count c n t) := by
  induction n generalizing t with
  | zero => simp [cost, count]
  | succ n ih =>
    have := count_le c n (t+1)
    rw [cost, count, ih]
    cases e : c t
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [show n+1-count c n (t+1) = n-count c n (t+1)+1 by omega, Nat.pow_succ]
      ac_rfl
    · simp only [↓reduceIte]
      rw [show n+1-(1+count c n (t+1)) = n-count c n (t+1) by omega,
          Nat.add_comm 1, Nat.pow_succ]
      ac_rfl

private theorem miss_step (s f k : Nat) (p : Plan) (n t a : Nat) (h : History)
    (edge : a+(n+1) = k+1) :
    value s f (overflow k) (run p) (n+1) t h a =
      (if p t h = h.now then f else s) *
      value s f (overflow k) (run p) n (t+1)
        (step h (decide (p t h = h.now))) (a+1) := by
  rw [value]
  have room : a+n ≤ k := by omega
  cases h with
  | mk b rest =>
    cases b <;> cases eq : p t _ <;>
      simp [run, miss, eq, below_capacity s f k _ n (t+1) _ a room]

/-- At the first saturated horizon there is exactly one trajectory
on which all actions miss. On that branch a locked port must oppose
the last true state. -/
theorem lower (s f k : Nat) (hs : f ≤ s) (c : Nat → Bool) (p : Plan)
    (ok : Honors c p) (n t a : Nat) (h : History) (edge : a+n = k+1)
    (locked : c t = false → p t h = !h.now) :
    cost s f c n t ≤ value s f (overflow k) (run p) n t h a := by
  induction n generalizing t a h with
  | zero => simp only [cost, value, overflow]; omega
  | succ n ih =>
    rw [cost, miss_step _ _ _ _ _ _ _ _ edge]
    apply Nat.mul_le_mul
    · cases e : c t
      · rw [locked e]
        cases h.now <;> exact Nat.le_refl _
      · simp only [↓reduceIte]
        split <;> omega
    · apply ih _ _ _ (by omega)
      intro lock
      rw [ok _ _ _ lock]
      simp only [step]
      cases h.now <;> cases p t h <;> rfl

/-- Start with b at slot 1. Toggle at each later permitted date.
No outcome or report is needed after initialization. -/
def sequence (c : Nat → Bool) (b : Bool) : Nat → Bool
  | 0 => !b
  | t+1 => if c (t+1) then !sequence c b t else sequence c b t

def advance (c : Nat → Bool) (b : Bool) : Plan := fun t _ => sequence c b t

theorem legal (c : Nat → Bool) (b : Bool) : Honors c (advance c b) := by
  intro t h u e
  simp [advance, sequence, e]

theorem realizes (s f k : Nat) (c : Nat → Bool) (b : Bool)
    (n t a : Nat) (h : History) (edge : a+n = k+1)
    (ready : sequence c b t = if c t then h.now else !h.now) :
    value s f (overflow k) (run (advance c b)) n t h a = cost s f c n t := by
  induction n generalizing t a h with
  | zero => simp only [cost, value, overflow]; omega
  | succ n ih =>
    rw [cost, miss_step _ _ _ _ _ _ _ _ edge]
    congr 1
    · simp only [advance, ready]
      cases c t <;> cases h.now <;> rfl
    · apply ih _ _ _ (by omega)
      simp only [sequence, advance, ready, step]
      cases c t <;> cases c (t+1) <;> cases h.now <;> rfl

/-- Capacity K=k+1, K+1 offers. The first route is free to choose.
The final service decision has no effect on these drops. -/
theorem optimum (s f k : Nat) (hs : f ≤ s) (c : Nat → Bool) (first : c 1 = true)
    (h : History) (p : Plan) (ok : Honors c p) :
    let r := count c (k+1) 1
    let loss := fun q => tree s f (k+2) h
      (fun w => Routing.drops k (events (run q) (k+2) 1 w))
    Honors c (advance c h.now) ∧
    loss (advance c h.now) = (s+f) * (f^r * s^(k+1-r)) ∧
    loss (advance c h.now) ≤ loss p := by
  dsimp only
  refine ⟨legal c h.now, ?_⟩
  rw [drops_value, drops_value, realizes s f k _ _ _ _ _ _ (by omega)
    (by simp [sequence, first])]
  exact ⟨congrArg ((s+f) * ·) (closed ..), Nat.mul_le_mul_left _
    (lower s f k hs c p ok _ _ _ _ (by omega) (by simp [first]))⟩

/-- Example at K=5. With a change allowed at 1,4 the minimum
drop mass before the final innovation is 27, compared to 1 for ACK. -/
theorem two_choices :
    count (fun t => decide (t%3 = 1)) 5 1 = 2 ∧
    cost 3 1 (fun t => decide (t%3 = 1)) 5 1 = 27 ∧
    cost 3 1 (fun _ => false) 4 2 = 81 := by decide

end Forecast.Calendar
