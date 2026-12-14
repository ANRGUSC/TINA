import Sea.Cycles

/-! A single interleaved admission history satisfies the storage bound
for every selected subset of sources. No stability is needed along the
history or at either endpoint. -/
namespace Pressure

variable {V : Type} [DecidableEq V] {G : Net V} {s : V}
  {x y z u : Q V} {is js : List V} {a : Nat}

/-- The list records accepted sources in order. Internal moves can occur
before, between, and after additions. -/
inductive Input (G : Net V) : Q V → Q V → List V → Prop
| refl {x} : Input G x x []
| add {x y i is} (space : x i < G.cap i) (tail : Input G (inc x i) y is) :
    Input G x y (i :: is)
| move {x y z is} (step : Step G false x z) (tail : Input G z y is) :
    Input G x y is

theorem Input.append (p : Input G x y is) (r : Input G y z js) :
    Input G x z (is ++ js) := by
  induction p with
  | refl => exact r
  | add space _ ih => exact .add space (ih r)
  | move step _ ih => exact .move step (ih r)

theorem Input.of_fill (p : Fill G s x y a) : Input G x y (List.replicate a s) := by
  induction p with
  | refl => exact .refl
  | add space _ ih =>
    rw [List.replicate_succ]
    exact .add space ih
  | move step _ ih => exact .move step ih

theorem Input.mass_eq (p : Input G x y is) : mass G y = mass G x + is.length := by
  induction p with
  | refl => rfl
  | add _ _ ih =>
    rw [ih, mass_inc, List.length_cons]
    omega
  | move t _ ih =>
    rcases step_mass_cases t with same | ⟨bad, _⟩
    · rw [ih, same]
    · cases bad

private theorem inc_meet_balance (G : Net V) (x u : Q V) (i : V) :
    mass G (meet x u) + min (x i + 1) (u i) =
      mass G (meet (inc x i) u) + min (x i) (u i) := by
  have h := mass_change (q := meet x u) (r := meet (inc x i) u)
    G i (fun j hj => by simp [meet, inc, hj])
  simpa [meet, inc] using h

private theorem dec_meet_balance (G : Net V) (x u : Q V) (i : V) :
    mass G (meet x u) + min (x i - 1) (u i) =
      mass G (meet (dec x i) u) + min (x i) (u i) := by
  have h := mass_change (q := meet x u) (r := meet (dec x i) u)
    G i (fun j hj => by simp [meet, dec, hj])
  simpa [meet, dec] using h

/-- When the receiver already meets its bound, stability forces the
sender to be strictly above its own bound. Its departure then costs
nothing in the truncated mass. Otherwise the arrival counts in full. -/
theorem Step.meet_mass (step : Step G false x y) (st : Stable G false u) :
    mass G (meet x u) ≤ mass G (meet y u) := by
  cases step with
  | @hop i j h e space gate =>
    have ne : j ≠ i := by intro eq; subst j; omega
    have drop := dec_meet_balance G x u i
    have gain := inc_meet_balance G (dec x i) u j
    rw [show dec x i j = x j by simp [dec, ne]] at gain
    by_cases high : u j ≤ x j
    · have slope := (stable_iff.mp st).1 i j h e (by omega)
      omega
    · omega
  | out bad _ _ => cases bad

theorem Input.meet_mass (p : Input G x y is) (S : V → Bool)
    (st : Stable G false u) (full : ∀ i, S i = true → u i = G.cap i) :
    mass G (meet x u) + (is.filter S).length ≤ mass G (meet y u) := by
  induction p with
  | refl => exact Nat.le_refl _
  | @add x y i is space _ ih =>
    have gain := inc_meet_balance G x u i
    cases picked : S i with
    | false =>
      simp [picked]
      omega
    | true =>
      have cap := full i picked
      simp [picked]
      omega
  | move step _ ih =>
    have monotone := step.meet_mass st
    omega

/-- For each selector, any stable cover full on the selected sources
bounds all accepted additions from that subset, even when other sources
also add packets throughout the history. -/
theorem Input.subset_bound (p : Input G x y is) (S : V → Bool)
    (le : Below x u) (_vu : Below u G.cap) (st : Stable G false u)
    (full : ∀ i, S i = true → u i = G.cap i) :
    (is.filter S).length ≤ mass G u - mass G x := by
  have growth := p.meet_mass S st full
  have start : meet x u = x := funext fun i => Nat.min_eq_left (le i)
  rw [start] at growth
  have bound : Below (meet y u) u := fun _ => Nat.min_le_right _ _
  have finish := mass_mono G bound
  omega

end Pressure
