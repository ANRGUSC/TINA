import Sea.Decision

/-!
# Simulating one history from another for a specified target

A new history need not determine an old history pointwise. If a randomized
map on new histories reproduces the joint law of old history and target,
then every loss depending only on the target can be optimized at least as
well from the new history. An exact equality test allows ties. The target
restriction matters when discarded old samples are themselves part of the
world. No converse for randomized simulation is assumed here.
-/

namespace Routing.Decision

variable {W O Y T A : Type} [DecidableEq O] [DecidableEq Y] [DecidableEq T]

def Law.joint (P : Law W) (obs : W → O) (target : W → T) (x : O) (z : T) : Nat :=
  ((P.fiber obs x).fiber target z).mass

theorem Law.score_by_target (P : Law W) (obs : W → O) (target : W → T)
    (L : T → A → Nat) (x : O) (a : A) :
    P.score obs (L ∘ target) x a =
      (P.classes target).total (fun z => P.joint obs target x z * L z a) := by
  have he := (P.fiber obs x).partition target (L ∘ target) (fun _ => a)
  change P.score obs (L ∘ target) x a =
    (P.classes target).total (fun z => (P.fiber obs x).score target (L ∘ target) z a) at he
  rw [he]
  apply Law.total_congr
  intro z _
  rw [joint, ← Law.total_const]
  apply Law.total_congr
  intro w hw
  have hz : target w = z := by
    have hp := hw.2
    by_cases heq : target w = z
    · exact heq
    · simp [fiber, heq] at hp
  simp [hz]

/-- A rational kernel from y to x, with a common positive denominator.
Its rows need only cover transcripts represented in the finite law. -/
structure Garbling (P : Law W) (obs : W → O) (rich : W → Y) (target : W → T) where
  den : Nat
  positive : 0 < den
  K : Y → O → Nat
  rows : ∀ y ∈ (P.classes rich).worlds, (P.classes obs).total (K y) = den
  joint : ∀ x ∈ (P.classes obs).worlds, ∀ z ∈ (P.classes target).worlds,
    den * P.joint obs target x z =
      (P.classes rich).total (fun y => K y x * P.joint rich target y z)

variable {P : Law W} {obs : W → O} {rich : W → Y} {target : W → T}
    (g : Garbling P obs rich target) (L : T → A → Nat)

private theorem scale_right {U : Type} (Q : Law U) (f : U → Nat) (k : Nat) :
    Q.total f * k = Q.total (fun u => f u * k) := by
  rw [Nat.mul_comm, Q.scale]
  simp only [Nat.mul_comm k]

/-- Each coarse score is a nonnegative combination of new scores. -/
theorem Garbling.score (x : O) (hx : x ∈ (P.classes obs).worlds) (a : A) :
    g.den * P.score obs (L ∘ target) x a =
      (P.classes rich).total (fun y => g.K y x * P.score rich (L ∘ target) y a) := by
  rw [P.score_by_target, Law.scale]
  simp only [P.score_by_target rich, Law.scale]
  rw [(P.classes rich).swap (P.classes target)]
  apply Law.total_congr
  intro z hz
  rw [← Nat.mul_assoc, g.joint x hx z hz.1, scale_right]
  simp only [Nat.mul_assoc]

theorem Garbling.simulate (π : O → A) :
    g.den * P.risk obs (L ∘ target) π = (P.classes rich).total
      (fun y => (P.classes obs).total (fun x => g.K y x * P.score rich (L ∘ target) y (π x))) := by
  rw [P.partition, Law.scale, (P.classes rich).swap (P.classes obs)]
  exact Law.total_congr _ (fun x hx => g.score L x hx.1 (π x))

variable [Nonempty A]

private theorem baseline :
    g.den * P.value rich (L ∘ target) = (P.classes rich).total
      (fun y => (P.classes obs).total
        (fun x => g.K y x * least (P.score rich (L ∘ target) y))) := by
  rw [Law.value, Law.oracle, Law.scale]
  apply Law.total_congr
  intro y hy
  rw [← scale_right, g.rows y hy.1]

/-- Exact price of running any old rule through the random map. -/
theorem Garbling.gap (π : O → A) :
    g.den * P.risk obs (L ∘ target) π = g.den * P.value rich (L ∘ target) +
      (P.classes rich).total (fun y => (P.classes obs).total
        (fun x => g.K y x * excess (P.score rich (L ∘ target)) y (π x))) := by
  rw [g.simulate, baseline g, ← Law.total_add]
  apply Law.total_congr
  intro y _
  rw [← Law.total_add]
  apply Law.total_congr
  intro x _
  rw [← Nat.mul_add, excess, Nat.add_sub_of_le (least_le _ _)]

include g in
theorem Garbling.bound : P.value rich (L ∘ target) ≤ P.value obs (L ∘ target) := by
  have h := g.gap L (P.best obs (L ∘ target))
  rw [P.attain] at h
  exact Nat.le_of_mul_le_mul_left (by omega) g.positive

private theorem simulated_optimal_iff (π : O → A) :
    P.risk obs (L ∘ target) π = P.value rich (L ∘ target) ↔
      ∀ x ∈ (P.classes obs).worlds, ∀ y ∈ (P.classes rich).worlds, 0 < g.K y x →
        ∀ b, P.score rich (L ∘ target) y (π x) ≤ P.score rich (L ∘ target) y b := by
  have h := g.gap L π
  have hz : P.risk obs (L ∘ target) π = P.value rich (L ∘ target) ↔
      (P.classes rich).total (fun y => (P.classes obs).total
        (fun x => g.K y x * excess (P.score rich (L ∘ target)) y (π x))) = 0 := by
    constructor
    · intro he
      rw [he] at h
      omega
    · intro he
      rw [he, Nat.add_zero] at h
      exact Nat.eq_of_mul_eq_mul_left g.positive h
  rw [hz]
  simp only [Law.total_zero_iff, Law.live, Law.classes, Nat.zero_lt_one, and_true,
    Nat.mul_eq_zero, excess, ← least_iff]
  constructor
  · intro he x hx y hy hp
    have hn := (he y hy x hx).resolve_left (Nat.ne_of_gt hp)
    have hl := least_le (P.score rich (L ∘ target) y) (π x)
    omega
  · intro he y hy x hx
    rcases Nat.eq_zero_or_pos (g.K y x) with hz | hp
    · exact Or.inl hz
    · exact Or.inr (Nat.sub_eq_zero_of_le (Nat.le_of_eq (he x hx y hy hp)))

/-- For each old transcript there must be a common minimizer for all new
transcripts capable of producing it. Zero-probability rows add no constraints. -/
theorem Garbling.tie_iff :
    P.value obs (L ∘ target) = P.value rich (L ∘ target) ↔
      ∀ x ∈ (P.classes obs).worlds, ∃ a, ∀ y ∈ (P.classes rich).worlds, 0 < g.K y x →
        ∀ b, P.score rich (L ∘ target) y a ≤ P.score rich (L ∘ target) y b := by
  constructor
  · intro h x hx
    let π := P.best obs (L ∘ target)
    have he : P.risk obs (L ∘ target) π = P.value rich (L ∘ target) :=
      (P.attain _ _).trans h
    exact ⟨π x, (simulated_optimal_iff g L π).mp he x hx⟩
  · intro h
    let π : O → A := fun x => if hx : x ∈ (P.classes obs).worlds
      then Classical.choose (h x hx) else Classical.choice ‹Nonempty A›
    have he : P.risk obs (L ∘ target) π = P.value rich (L ∘ target) := by
      apply (simulated_optimal_iff g L π).mpr
      intro x hx
      simp only [π, dif_pos hx]
      exact Classical.choose_spec (h x hx)
    exact Nat.le_antisymm (Nat.le_trans (P.bound _ _ π) (Nat.le_of_eq he)) (g.bound L)

theorem Garbling.strict_iff :
    P.value rich (L ∘ target) < P.value obs (L ∘ target) ↔
      ∃ x ∈ (P.classes obs).worlds, ∀ a, ∃ y ∈ (P.classes rich).worlds, 0 < g.K y x ∧
        ∃ b, P.score rich (L ∘ target) y b < P.score rich (L ∘ target) y a := by
  have hm := g.bound L
  rw [show P.value rich (L ∘ target) < P.value obs (L ∘ target) ↔
      P.value obs (L ∘ target) ≠ P.value rich (L ∘ target) by omega]
  simp only [Ne, g.tie_iff L, Classical.not_forall, not_exists, Classical.not_imp,
    Nat.not_le, exists_prop]

end Routing.Decision

/-! ## A younger sample that cannot recover the older bit exactly -/

namespace Routing.Decision.Sample

abbrev Trace := Bool × Bool × Bool

def old (w : Trace) := w.1
def recent (w : Trace) := w.2.1
def now (w : Trace) := w.2.2

def transition (x y : Bool) : Nat := if x = y then 3 else 1

/-- Stationary fair sign, two steps, independent flip probability 1/4. -/
def law : Law Trace :=
  ⟨[(false,false,false), (false,false,true), (false,true,false), (false,true,true),
    (true,false,false), (true,false,true), (true,true,false), (true,true,true)],
   fun w => transition (old w) (recent w) * transition (recent w) (now w)⟩

/-- Running the transition backward reproduces the joint law with the target. -/
def reverseStep : Garbling law old recent now where
  den := 4
  positive := by decide
  K := transition
  rows := by intro y _; cases y <;> rfl
  joint := by intro x _ z _; cases x <;> cases z <;> rfl

theorem no_projection : ¬law.refines recent old := by
  intro h
  have he := h (false,false,false) (by constructor <;> decide)
               (true,false,false) (by constructor <;> decide) rfl
  exact Bool.false_ne_true he

def error (z a : Bool) : Nat := if z = a then 0 else 1

theorem prediction :
    law.mass = 32 ∧ law.value old (error ∘ now) = 12 ∧
      law.value recent (error ∘ now) = 8 := by
  have cover (x : Bool) : x ∈ [false,true] := by cases x <;> decide
  rw [← law.finite_attain old _ false [true] cover,
      ← law.finite_attain recent _ false [true] cover]
  exact ⟨rfl, rfl, rfl⟩

end Routing.Decision.Sample
