import Sea.Paths
import Sea.Cycles

/-!
# Warm service under capacity and route improvements

A queue contributes the excess of its peak over its recovery base.
The base can rise when a full queue gains storage. Wherever the old
contribution was positive, however, an admissible outlet walk survives
the expansion and still bounds the new base.
-/
namespace Pressure

variable {V : Type} {G H : Net V} {s v : V} {e b f c : Q V} {a : Nat}

/-- Service decomposes into nonnegative contributions, one per queue. -/
theorem service_mass (G : Net V) (e b : Q V) :
    service G e b = mass G (fun v => e v - b v) := by
  unfold service
  apply (Nat.sub_eq_iff_eq_add (mass_mono G (meet_le e b))).mpr
  unfold mass meet
  induction G.nodes with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Every old link and exit has a replacement with the same endpoints
and at most its old penalty. Extra links and exits are unrestricted. -/
structure Expansion (G H : Net V) : Prop where
  cap : Below G.cap H.cap
  edge : ∀ {u v h}, G.edge u v h → ∃ k, H.edge u v k ∧ k ≤ h
  outlet : ∀ {u h}, G.outlet u h → ∃ k, H.outlet u k ∧ k ≤ h

theorem SourceWalk.expand (w : SourceWalk G s v a) (p : Expansion G H) :
    ∃ d, SourceWalk H s v d ∧ a ≤ d := by
  induction w with
  | start => exact ⟨_, .start, p.cap s⟩
  | @hop x y h n _ edge ih =>
    obtain ⟨d, prior, le⟩ := ih
    obtain ⟨k, link, cheaper⟩ := p.edge edge
    have := p.cap y
    exact ⟨_, .hop prior link, by omega⟩

theorem OutletWalk.expand (w : OutletWalk G v a) (p : Expansion G H) :
    ∃ d, OutletWalk H v d ∧ d ≤ a := by
  induction w with
  | exit port =>
    obtain ⟨k, out, le⟩ := p.outlet port
    exact ⟨k, .exit out, le⟩
  | @hop x y h n edge _ room ih =>
    obtain ⟨d, tail, le⟩ := ih
    obtain ⟨k, link, cheaper⟩ := p.edge edge
    have := p.cap y
    exact ⟨_, .hop link tail (by omega), Nat.add_le_add le cheaper⟩

variable [DecidableEq V]

/-- The finite vertex list may be ordered differently in the two networks. -/
theorem mass_independent (G H : Net V) (q : Q V) : mass G q = mass H q := by
  by_cases pos : ∃ i, 0 < q i
  · obtain ⟨i, hi⟩ := pos
    have left := mass_dec G hi
    have right := mass_dec H hi
    have ih := mass_independent G H (dec q i)
    omega
  · have empty : q = bot := by
      funext i
      exact Nat.eq_zero_of_not_pos (fun hi => pos ⟨i, hi⟩)
    have zero (K : Net V) : mass K bot = 0 := by
      unfold mass bot
      induction K.nodes with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    rw [empty, zero, zero]
termination_by mass G q
decreasing_by omega

theorem Base.room_iff_walk (bp : Base G b) (v : V) :
    b v < G.cap v ↔ ∃ a, OutletWalk G v a ∧ a < G.cap v := by
  constructor
  · intro room
    exact ⟨b v, bp.attains room, room⟩
  · rintro ⟨_, w, room⟩
    exact Nat.lt_of_le_of_lt (w.bound bp.stable) room

/-- If the base fills the source, it already dominates the least peak.
Conversely, room at the source contributes at least one unit of service. -/
theorem service_pos_iff (ep : Peak G s e) (bp : Base G b) :
    0 < service G e b ↔ b s < G.cap s := by
  unfold service
  constructor
  · intro pos
    apply Nat.lt_of_not_ge
    intro full
    have le := ep.least bp.valid bp.stable.internal (Nat.le_antisymm (bp.valid s) full)
    have fixed : residue e b = e := by
      funext i
      exact Nat.min_eq_left (le i)
    rw [fixed] at pos
    omega
  · intro room
    apply Nat.lt_of_not_ge
    intro zero
    have le : Below (residue e b) e := meet_le _ _
    have upper := mass_mono G le
    have same := eq_of_mass G le (by omega)
    have eq : min (e s) (b s) = e s := congrFun same s
    have := ep.full
    omega

/-- A positive cycle needs an admissible route with strict slack even
at its origin. Every downstream strict test is built into OutletWalk. -/
theorem service_pos_iff_walk (ep : Peak G s e) (bp : Base G b) :
    0 < service G e b ↔ ∃ a, OutletWalk G s a ∧ a < G.cap s :=
  (service_pos_iff ep bp).trans (bp.room_iff_walk s)

theorem Expansion.peak_mono (p : Expansion G H) (old : Peak G s e) (new : Peak H s f) :
    Below e f := by
  intro i
  by_cases pos : 0 < e i
  · obtain ⟨_, w, le⟩ := (old.attains pos).expand p
    exact Nat.le_trans le (w.bound new.stable new.full)
  · omega

theorem Expansion.base_of_room (p : Expansion G H) (old : Base G b) (new : Base H c)
    (room : b v < G.cap v) : c v ≤ b v := by
  obtain ⟨_, w, le⟩ := (old.attains room).expand p
  exact Nat.le_trans (w.bound new.stable) le

theorem Expansion.contribution_mono (p : Expansion G H)
    (ep : Peak G s e) (bp : Base G b) (fp : Peak H s f) (cp : Base H c) :
    Below (fun i => e i - b i) (fun i => f i - c i) := by
  intro i
  change e i - b i ≤ f i - c i
  by_cases room : b i < G.cap i
  · have := p.peak_mono ep fp i
    have := p.base_of_room bp cp room
    omega
  · have := ep.valid i
    omega

/-- Expanding any collection of buffers, adding routes or replacing
links and outlets by cheaper ones cannot reduce warm service. -/
theorem Expansion.service_mono (p : Expansion G H)
    (ep : Peak G s e) (bp : Base G b) (fp : Peak H s f) (cp : Base H c) :
    service G e b ≤ service H f c := by
  rw [service_mass, service_mass, mass_independent G H]
  exact mass_mono H (p.contribution_mono ep bp fp cp)

end Pressure
