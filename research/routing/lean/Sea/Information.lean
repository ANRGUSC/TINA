import Sea.Capacity

/-!
Equal information at maximal unpredictability. Every slot has exactly one
working link chosen by a *new independent fair bit*. Rules must attempt
one transmission per slot. A rule is allowed the whole past, even the
correct link identities, but never the current bit. Freeze private randomness
or unrelated side information before applying the theorem.
-/
namespace Routing.Information

/-- The most recent previous truth is at the head. -/
abbrev Policy := List Bool → Bool

/-- Sum a statistic over the binary tree of all possible future links.
The rule chooses before the current bit is exposed. -/
def paths (p : Policy) : Nat → List Bool → (List Slot → Nat) → Nat
  | 0, _, g => g []
  | n+1, past, g =>
    paths p n (false :: past) (fun xs => g ((if p past then .fail else .hit) :: xs)) +
    paths p n (true :: past) (fun xs => g ((if p past then .hit else .fail) :: xs))

/-- A reference tree of independent fair hit/failure words. -/
def words : Nat → (List Slot → Nat) → Nat
  | 0, g => g []
  | n+1, g =>
    words n (fun xs => g (.hit :: xs)) + words n (fun xs => g (.fail :: xs))

/-- The rule can only exchange the two equally weighted children. -/
theorem distribution (p : Policy) (n : Nat) (past : List Bool) (g : List Slot → Nat) :
    paths p n past g = words n g := by
  induction n generalizing past g with
  | zero => rfl
  | succ n ih =>
    rw [paths, words, ih, ih]
    cases h : p past
    · rfl
    · exact Nat.add_comm ..

theorem normalizer (n : Nat) : words n (fun _ => 1) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words]
    change words n (fun _ => 1) + words n (fun _ => 1) = _
    rw [ih, Nat.pow_succ, Nat.mul_two]

theorem no_history_advantage (p q : Policy) (n : Nat) (past past' : List Bool)
    (g : List Slot → Nat) : paths p n past g = paths q n past' g := by
  rw [distribution,distribution]

theorem metrics_tie (p q : Policy) (k n : Nat) :
    paths p n [] (drops k) = paths q n [] (drops k) ∧
    paths p n [] (delivered k) = paths q n [] (delivered k) ∧
    paths p n [] (attempts k) = paths q n [] (attempts k) := by
  simp only [distribution, and_self]

end Routing.Information

/-!
A different obstruction concerns *nested* observations. Allow arbitrary
causal observations of a controlled state, including memory. E.g., an old
network summary paired with the fresh local signal projects onto that same
signal. Within unrestricted policy classes, a larger observation can
always copy the smaller rule. This survives feedback into the state.
-/
namespace Observation

variable {S E A O V : Type}

def evolve (step : S → E → A → S) (obs : S → E → O) (p : O → A) :
    S → List E → S
  | s, [] => s
  | s, e :: es => evolve step obs p (step s e (p (obs s e))) es

theorem simulation (step : S → E → A → S) (localObs : S → E → O)
    (richObs : S → E → V) (project : V → O)
    (recover : ∀ s e, project (richObs s e) = localObs s e) (p : O → A)
    (s : S) (es : List E) :
    evolve step richObs (p ∘ project) s es = evolve step localObs p s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp only [evolve, Function.comp_apply, recover, ih]

/-- This quantifier order picks a single copier before the external trace. -/
theorem retain_live (step : S → E → A → S) (now : S → E → O)
    (old : S → E → V) (p : O → A) :
    ∃ q : O × V → A, ∀ s es,
      evolve step (fun u e => (now u e, old u e)) q s es = evolve step now p s es := by
  exact ⟨p ∘ Prod.fst, simulation step now _ Prod.fst (fun _ _ => rfl) p⟩

end Observation
