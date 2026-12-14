import Sea.Profiles
import Sea.Graded

/-! Exact storage, eligibility for loss, and gated recovery.
A Fill can interleave admissions and internal transfers freely. A Burst
requires a stable final state. Unadmitted offers occur only after a
stable state with a full source, where further offers change nothing. -/
namespace Pressure
variable {V : Type} [DecidableEq V] {G : Net V} {s : V}
  {x y z e b : Q V} {a n k : Nat}

inductive Fill (G : Net V) (s : V) : Q V → Q V → Nat → Prop
| refl {x} : Fill G s x x 0
| add {x y a} (space : x s < G.cap s) (tail : Fill G s (inc x s) y a) :
    Fill G s x y (a+1)
| move {x z y a} (step : Step G false x z) (tail : Fill G s z y a) :
    Fill G s x y a

structure Burst (G : Net V) (s : V) (x : Q V) (n : Nat) (y : Q V) (a : Nat) : Prop where
  fill : Fill G s x y a
  rested : Stable G false y
  count : a ≤ n
  refusal : a = n ∨ y s = G.cap s

theorem Fill.mass_eq (p : Fill G s x y a) : mass G y = mass G x + a := by
  induction p with
  | refl => rfl
  | add _ _ ih => rw [ih, mass_inc]; omega
  | move t _ ih =>
    rcases step_mass_cases t with h | ⟨bad, _⟩
    · rw [ih, h]
    · cases bad

theorem Fill.trace (p : Fill G s x y a) : ∃ k, Trace G false s x y a k := by
  induction p with
  | refl => exact ⟨0, .refl⟩
  | add _ _ ih => obtain ⟨k,t⟩ := ih; exact ⟨k,.add t⟩
  | move h _ ih => obtain ⟨k,t⟩ := ih; exact ⟨_,.move h t⟩

theorem Fill.upper (p : Fill G s x y a) (st : Stable G false e)
    (full : e s = G.cap s) (le : Below x e) : Below y e := by
  induction p with
  | refl => exact le
  | add room _ ih =>
    apply ih
    intro i
    by_cases h : i = s
    · subst i
      simp only [inc, if_pos rfl, full]
      exact room
    · simpa [inc,h] using le i
  | move t _ ih => exact ih (t.upper st le)

theorem Fill.valid (p : Fill G s x y a) (le : Below x G.cap) : Below y G.cap :=
  p.upper (stable_cap G) rfl le

theorem Fill.lower (p : Fill G s x y a) (st : Stable G false b)
    (lo : Below b x) : Below b y := by
  induction p with
  | refl => exact lo
  | add _ _ ih =>
    apply ih
    intro i
    have := lo i
    simp only [inc]
    split <;> omega
  | move t _ ih => exact ih (t.lower st lo)

theorem Run.concat_fill (p : Run G false x y k) (f : Fill G s y z a) :
    Fill G s x z a := by
  induction p with
  | refl => exact f
  | more t _ ih => exact .move t (ih f)

/-- An admissible execution always exists. This construction settles
between arrivals, a stronger convention than the Burst relation needs. -/
theorem burst_exists (G : Net V) (s : V) (x : Q V) (vx : Below x G.cap)
    (n : Nat) : ∃ y a, Burst G s x n y a := by
  induction n generalizing x with
  | zero =>
    obtain ⟨y,_,run,st⟩ := settle_exists G false x
    exact ⟨y,0,run.concat_fill .refl,st,Nat.le_refl _,.inl rfl⟩
  | succ n ih =>
    obtain ⟨y,_,run,st⟩ := settle_exists G false x
    have vy := run.upper (stable_cap G) vx
    rcases Nat.eq_or_lt_of_le (vy s) with full | room
    · exact ⟨y,0,run.concat_fill .refl,st,Nat.zero_le _,.inr full⟩
    · have val : Below (inc y s) G.cap :=
        (Fill.add (s:=s) (G:=G) room .refl).valid vy
      obtain ⟨z,a,t⟩ := ih _ val
      refine ⟨z,a+1,run.concat_fill (.add room t.fill),t.rested,Nat.succ_le_succ t.count,?_⟩
      exact t.refusal.imp_left (fun h => congrArg Nat.succ h)

theorem peak_exists (G : Net V) (s : V) : ∃ e, Peak G s e := by
  obtain ⟨e,a,p⟩ := burst_exists G s bot (bot_le _) (mass G G.cap + 1)
  have val := p.fill.valid (bot_le _)
  have full : e s = G.cap s := by
    have size := p.fill.mass_eq
    have le := mass_mono G val
    exact p.refusal.resolve_left (by omega)
  exact ⟨e,val,p.rested,full,fun _ st f => p.fill.upper st f (bot_le _)⟩

theorem base_exists (G : Net V) : ∃ b, Base G b := by
  obtain ⟨b,_,run,st⟩ := settle_exists G true G.cap
  exact ⟨b,run.upper (stable_cap G) (.refl _),st,fun vx sx => run.lower sx vx⟩

theorem Peak.unique (p : Peak G s x) (r : Peak G s y) : x = y :=
  (p.least r.valid r.stable r.full).antisymm (r.least p.valid p.stable p.full)

theorem Base.unique (p : Base G x) (r : Base G y) : x = y :=
  (r.greatest p.valid p.stable).antisymm (p.greatest r.valid r.stable)

/-- Peak above a stable initial profile is the pointwise join. -/
theorem Peak.saturated (p : Peak G s e) (vx : Below x G.cap)
    (sx : Stable G false x) (f : Fill G s x y a)
    (sy : Stable G false y) (full : y s = G.cap s) : y = join x e := by
  have ub := f.upper (sx.joined p.stable)
    (show join x e s = G.cap s from by simp [join,p.full,Nat.max_eq_right (vx s)]) (le_join x e)
  apply ub.antisymm
  intro i
  exact Nat.max_le.mpr ⟨f.lower sx (.refl _) i, p.least (f.valid vx) sy full i⟩

def room (G : Net V) (x e : Q V) := mass G (join x e) - mass G x

theorem Peak.burst (p : Peak G s e) (vx : Below x G.cap)
    (sx : Stable G false x) (t : Burst G s x n y a) :
    a = min n (room G x e) ∧ (y = join x e ↔ room G x e ≤ n) := by
  have up := t.fill.upper (sx.joined p.stable)
    (show join x e s = G.cap s from by simp [join,p.full,Nat.max_eq_right (vx s)]) (le_join x e)
  have hn := t.count
  have ha := t.fill.mass_eq
  have le := mass_mono G up
  have alternative : a = n ∨ y = join x e :=
    t.refusal.imp_right (p.saturated vx sx t.fill t.rested)
  have eqn : a = n ∨ mass G y = mass G (join x e) :=
    alternative.imp_right (congrArg (mass G))
  unfold room
  exact ⟨by omega, fun h => by rw [← h]; omega, fun h => eq_of_mass G up (by omega)⟩

theorem Peak.overflow (p : Peak G s e) (vx : Below x G.cap)
    (sx : Stable G false x) (t : Burst G s x n y a) :
    n - a = n - room G x e := by
  rw [(p.burst vx sx t).1]
  omega

/-- Recovery begins from an internally stable vector. The actual
residue is a meet, even if the capacity constraint binds downstream. -/
theorem Base.recovery (p : Base G b) (vx : Below x G.cap)
    (sx : Stable G false x) (run : Run G true x y n) (sy : Stable G true y) :
    y = meet x b ∧ n = mass G x - mass G (meet x b) := by
  have up := run.upper sx (.refl _)
  have hi := p.greatest (up.trans vx) sy
  have lo := run.lower (sx.met p.stable) (meet_le _ _)
  have eq := lo.antisymm (fun i => Nat.le_min.mpr ⟨up i,hi i⟩)
  have hm := run_mass run
  rw [eq]
  exact ⟨rfl,by omega⟩

end Pressure
