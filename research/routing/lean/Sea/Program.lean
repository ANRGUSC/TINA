import Sea.Cycles

/-! A finite list of saturation or relaxation operations on a fixed internal
graph. The source and the enabled exits (including thresholds) can vary.
The order of operations matters. Repeating the same list adds no new
boundary state. The result concerns occupancies only. -/
namespace Pressure

variable {V : Type} [DecidableEq V] {G : Net V} {x y z : Q V}

def Ready (G : Net V) (x : Q V) : Prop := Below x G.cap ∧ Stable G false x

def ports (G : Net V) (p : V → Nat → Prop) : Net V := {G with outlet := p}

theorem ports_internal (G : Net V) (p : V → Nat → Prop) (x : Q V) :
    Stable (ports G p) false x ↔ Stable G false x := by
  simp [stable_iff,ports]

inductive Action (G : Net V) where
| load (s : V) (e : Q V) (cert : Peak G s e)
| drain (p : V → Nat → Prop) (b : Q V) (cert : Base (ports G p) b)

def Action.eval : Action G → Q V → Q V
| .load _ e _, x => join x e
| .drain _ b _, x => meet x b

def Action.Runs : Action G → Q V → Q V → Prop
| .load s _ _, x, y => ∃ n a, Burst G s x n y a ∧ y s = G.cap s
| .drain p _ _, x, y => ∃ d, Run (ports G p) true x y d ∧ Stable (ports G p) true y

theorem Action.ready (op : Action G) (hx : Ready G x) : Ready G (op.eval x) := by
  cases op with
  | load s e cert =>
    exact ⟨fun i => Nat.max_le.mpr ⟨hx.1 i,cert.valid i⟩, hx.2.joined cert.stable⟩
  | drain p b cert =>
    exact ⟨(meet_le _ _).trans hx.1,
      (ports_internal G p _).mp (((ports_internal G p _).mpr hx.2).met cert.stable).internal⟩

theorem Action.exact (op : Action G) (hx : Ready G x) : op.Runs x y ↔ y = op.eval x := by
  cases op with
  | load s e cert =>
    constructor
    · rintro ⟨_,_,t,full⟩
      exact cert.saturated hx.1 hx.2 t.fill t.rested full
    · rintro rfl
      obtain ⟨y,a,t⟩ := burst_exists G s x hx.1 (room G x e)
      have eq := (cert.burst hx.1 hx.2 t).2.mpr (Nat.le_refl _)
      subst y
      exact ⟨_,_,t,by simp [Action.eval,join,cert.full,Nat.max_eq_right (hx.1 s)]⟩
  | drain p b cert =>
    have st := (ports_internal G p _).mpr hx.2
    constructor
    · rintro ⟨_,run,sy⟩
      exact (cert.recovery hx.1 st run sy).1
    · rintro rfl
      obtain ⟨y,d,run,sy⟩ := settle_exists (ports G p) true x
      have eq := (cert.recovery hx.1 st run sy).1
      subst y
      exact ⟨d,run,sy⟩

/-- A program stores its final operation on the outside. -/
inductive Program (G : Net V) where
| empty
| snoc (prefixOps : Program G) (last : Action G)

namespace Program
def eval : Program G → Q V → Q V
| .empty, x => x
| .snoc p a, x => a.eval (p.eval x)

def Runs : Program G → Q V → Q V → Prop
| .empty, x, y => y = x
| .snoc p a, x, y => ∃ z, p.Runs x z ∧ a.Runs z y

theorem ready (p : Program G) (hx : Ready G x) : Ready G (p.eval x) := by
  induction p with
  | empty => exact hx
  | snoc _ a ih => exact a.ready ih

theorem exact (p : Program G) (hx : Ready G x) : p.Runs x y ↔ y = p.eval x := by
  induction p generalizing y with
  | empty => rfl
  | snoc p a ih =>
    constructor
    · rintro ⟨z,first,last⟩
      rw [(ih.mp first)] at last
      exact (a.exact (p.ready hx)).mp last
    · rintro rfl
      exact ⟨_,(ih.mpr rfl),(a.exact (p.ready hx)).mpr rfl⟩

/-- Empty and full are sufficient probes to determine every coordinate
of the output for every valid starting profile in the formula. -/
theorem clamp (p : Program G) (vx : Below x G.cap) (i : V) :
    p.eval x i = min (max (x i) (p.eval bot i)) (p.eval G.cap i) := by
  induction p with
  | empty =>
    have vi := vx i
    simp [eval,bot, Nat.min_eq_left vi]
  | snoc p a ih =>
    cases a <;> simp only [eval,Action.eval,join,meet] <;> omega

theorem idempotent (p : Program G) (hx : Ready G x) :
    p.eval (p.eval x) = p.eval x := by
  funext i
  have first := p.clamp hx.1 i
  have next := p.clamp (p.ready hx).1 i
  omega

theorem repeat_once (p : Program G) (hx : Ready G x) (first : p.Runs x y) :
    p.Runs y z ↔ z = y := by
  have h := (p.exact hx).mp first
  subst y
  rw [p.exact (p.ready hx),p.idempotent hx]

/-- End-to-end operational version. Both probe results are actual
executions and the intervening schedule choices are unrestricted. -/
theorem two_probes (p : Program G) (hx : Ready G x) {low high}
    (left : p.Runs bot low) (right : p.Runs G.cap high) :
    p.Runs x y ↔ ∀ i, y i = min (max (x i) (low i)) (high i) := by
  have l := (p.exact ⟨bot_le _,stable_bot _ _⟩).mp left
  have h := (p.exact ⟨Below.refl _,stable_cap _⟩).mp right
  subst low high
  rw [p.exact hx]
  exact ⟨fun h i => h ▸ p.clamp hx.1 i,
    fun e => funext fun i => (e i).trans (p.clamp hx.1 i).symm⟩

end Program
end Pressure
