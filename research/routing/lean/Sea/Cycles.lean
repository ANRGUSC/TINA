import Sea.Saturation

/-! An actual service cycle, including releases while the differential
gate stays active. We count delivered packets, not ages or identities. -/
namespace Pressure

variable {V : Type} [DecidableEq V] {G : Net V} {s : V}
  {q r x y z e b : Q V} {a d n : Nat}

def residue (e b : Q V) := meet e b
def service (G : Net V) (e b : Q V) := mass G e - mass G (residue e b)

structure Episode (G : Net V) (s : V) (x : Q V) (n : Nat) (y z : Q V)
    (a d : Nat) : Prop where
  burst : Burst G s x n y a
  recovery : Run G true y z d
  rested : Stable G true z

theorem episode_exists (G : Net V) (s : V) (vx : Below x G.cap) (n : Nat) :
    ∃ y z a d, Episode G s x n y z a d := by
  obtain ⟨y,a,p⟩ := burst_exists G s x vx n
  obtain ⟨z,d,run,st⟩ := settle_exists G true y
  exact ⟨y,z,a,d,p,run,st⟩

theorem Episode.endpoints (t : Episode G s x n y z a d) (ep : Peak G s e)
    (bp : Base G b) (vx : Below x G.cap) (sx : Stable G false x) :
    a = min n (room G x e) ∧ (y = join x e ↔ room G x e ≤ n) ∧
    z = meet y b ∧ d = mass G y - mass G z := by
  obtain ⟨ac,full⟩ := ep.burst vx sx t.burst
  obtain ⟨stop,card⟩ := bp.recovery (t.burst.fill.valid vx) t.burst.rested t.recovery t.rested
  exact ⟨ac,full,stop,by rw [stop]; exact card⟩

theorem Episode.cold (t : Episode G s bot n y z a d) (ep : Peak G s e)
    (bp : Base G b) (many : mass G e ≤ n) :
    y = e ∧ z = residue e b ∧ a = mass G e ∧ d = service G e b := by
  obtain ⟨ac,full,stop,card⟩ := t.endpoints ep bp (bot_le _) (stable_bot G false)
  have zero : mass G bot = 0 := by
    unfold mass bot
    induction G.nodes with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  have size : room G bot e = mass G e := by
    rw [room, join_of_le (bot_le _), zero, Nat.sub_zero]
  have pe := full.mpr (by omega)
  rw [join_of_le (bot_le _)] at pe
  subst y
  subst z
  exact ⟨rfl,rfl,by omega,card⟩

theorem residue_valid (ep : Peak G s e) (b : Q V) :
    Below (residue e b) G.cap := (meet_le _ _).trans ep.valid

/-- Even short bursts from the warmed state return to the same state.
The new burst can end in a nonunique internally stable intermediate vector. -/
theorem Episode.warm (t : Episode G s (residue e b) n y z a d) (ep : Peak G s e)
    (bp : Base G b) :
    a = min n (service G e b) ∧ (y = e ↔ service G e b ≤ n) ∧
    z = residue e b ∧ d = a := by
  have rs := ep.stable.met bp.stable
  obtain ⟨ac,full,stop,_⟩ := t.endpoints ep bp (residue_valid ep b) rs.internal
  have le : Below (residue e b) e := meet_le e b
  have same := join_of_le le
  rw [room, same] at ac
  rw [room, same] at full
  have lower := t.burst.fill.lower rs.internal (.refl _)
  have upper := t.burst.fill.upper ep.stable ep.full le
  have ret : z = residue e b := by
    rw [stop]
    funext i
    have lo : min (e i) (b i) ≤ y i := lower i
    have up := upper i
    simp only [residue,meet]
    omega
  have all := t.burst.fill.mass_eq
  have exit := run_mass t.recovery
  rw [ret] at exit
  exact ⟨ac,full,ret,by omega⟩

/-- Length-varying bursts. Admission and recovery schedules remain arbitrary. -/
inductive History (G : Net V) (s : V) : Q V → List Nat → Q V → Nat → Nat → Prop
| done {x} : History G s x [] x 0 0
| next {x y z r n a d ns lost sent}
    (t : Episode G s x n y z a d) (rest : History G s z ns r lost sent) :
    History G s x (n :: ns) r (n - a + lost) (d + sent)

theorem History.warm (ep : Peak G s e) (bp : Base G b) {ns : List Nat}
    (h : History G s x ns r a d) (start : x = residue e b) :
    r = residue e b ∧ a = (ns.map (fun m => m - service G e b)).sum ∧
    d = (ns.map (fun m => min m (service G e b))).sum := by
  induction h with
  | done => exact ⟨start,rfl,rfl⟩
  | next t _ ih =>
    subst_vars
    obtain ⟨ac,_,ret,eq⟩ := t.warm ep bp
    obtain ⟨endq,lost,sent⟩ := ih ret
    simp only [List.map_cons,List.sum_cons,eq,ac,lost,sent,endq]
    simp only [true_and,and_true]
    omega

end Pressure
