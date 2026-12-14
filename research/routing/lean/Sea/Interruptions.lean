import Sea.Cycles

/-!
Recovery after arbitrary finite service interruptions. Occupancy tests in
each successful move use the current queues. The move must remain legal in
the original graph. There is no restriction on pauses, and no need to settle
before an arrival. A pause may represent a failed attempt retaining its
packet, a rejected offer, or an idle slot.
-/
namespace Pressure.Interruptions

variable {V : Type} [DecidableEq V] {G H : Net V} {S : V → Prop}
  {x y z e b : Q V} {a d f k : Nat} {live : Bool}

/-- The temporary network can omit edges or ports and raise penalties.
    Capacity and the original pressure tests are retained. -/
structure Restriction (G H : Net V) : Prop where
  cap : H.cap = G.cap
  edge : ∀ {u v k}, H.edge u v k → ∃ h, G.edge u v h ∧ h ≤ k
  outlet : ∀ {u k}, H.outlet u k → ∃ h, G.outlet u h ∧ h ≤ k

theorem Restriction.legal (sub : Restriction G H) (move : Step H live x y) :
    Step G true x y := by
  cases move with
  | hop edge room gate =>
    obtain ⟨_, h, le⟩ := sub.edge edge
    rw [sub.cap] at room
    exact .hop h room (by omega)
  | out _ port gate =>
    obtain ⟨_, h, le⟩ := sub.outlet port
    exact .out rfl h (by omega)

/-- The last three indices count accepted arrivals, successful exits and
    no-ops respectively. Sources can differ at every admission. -/
inductive Window (G : Net V) (S : V → Prop) : Q V → Q V → Nat → Nat → Nat → Prop
  | done {x} : Window G S x x 0 0 0
  | add {x y a d f s} (source : S s) (room : x s < G.cap s)
      (tail : Window G S (inc x s) y a d f) : Window G S x y (a+1) d f
  | move {x z y a d f} (step : Step G true x z) (tail : Window G S z y a d f) :
      Window G S x y a (mass G x - mass G z + d) f
  | pause {x y a d f} (tail : Window G S x y a d f) : Window G S x y a d (f+1)

/-- The temporary graph and availability of exits can vary at each move. -/
theorem Window.restricted (sub : Restriction G H) (step : Step H live x z)
    (tail : Window G S z y a d f) : Window G S x y a (mass G x - mass G z + d) f :=
  .move (sub.legal step) tail

/-- Interruption windows concatenate without a stability condition at the cut. -/
theorem Window.concat {a' d' f' : Nat} (w : Window G S x y a d f)
    (tail : Window G S y z a' d' f') :
    Window G S x z (a+a') (d+d') (f+f') := by
  induction w with
  | done => simpa using tail
  | add src room _ ih =>
    rw [Nat.succ_add]
    exact .add src room (ih tail)
  | move t _ ih =>
    rw [Nat.add_assoc]
    exact .move t (ih tail)
  | pause _ ih =>
    rw [Nat.succ_add]
    exact .pause (ih tail)

theorem Window.balance (w : Window G S x y a d f) :
    mass G y + d = mass G x + a := by
  induction w with
  | done => rfl
  | pause _ ih => exact ih
  | add _ _ _ ih => rw [mass_inc] at ih; omega
  | move t _ ih => have := step_mass t; omega

/-- Every prefix remains within the same lower and upper stable barriers. -/
theorem Window.bounds (w : Window G S x y a d f) (lo : Stable G true b)
    (hi : Stable G false e) (full : ∀ i, S i → e i = G.cap i)
    (lower : Below b x) (upper : Below x e) : Below b y ∧ Below y e := by
  induction w with
  | done => exact ⟨lower, upper⟩
  | pause _ ih => exact ih lower upper
  | move t _ ih => exact ih (t.lower lo lower) (t.upper hi upper)
  | @add x y a d f s source room _ ih =>
    apply ih
    · intro i
      have := lower i
      simp only [inc]
      split <;> omega
    · intro i
      by_cases h : i = s
      · subst i
        rw [inc, if_pos rfl, full s source]
        exact room
      · simpa [inc, h] using upper i

/-- At any cut, accepted minus delivered equals the excess occupancy.
    It cannot exceed the storage between the two barriers. -/
theorem Window.prefix (w : Window G S (residue e b) y a d f) (bp : Base G b)
    (hi : Stable G false e) (full : ∀ i, S i → e i = G.cap i) :
    Below (residue e b) y ∧ Below y e ∧
      a = d + (mass G y - mass G (residue e b)) ∧ a ≤ d + service G e b := by
  obtain ⟨lo, up⟩ := w.bounds (hi.met bp.stable) hi full (.refl _) (meet_le _ _)
  have eq := w.balance
  have ml : mass G (residue e b) ≤ mass G y := mass_mono G lo
  have mu := mass_mono G up
  refine ⟨lo, up, by omega, ?_⟩
  unfold service
  omega

/-- After service is restored, any live stable endpoint equals the initial
    residue. Only the endpoint must be stable. The interruption may end at
    a queue vector that still has legal internal moves. -/
theorem Window.recover (w : Window G S (residue e b) y a d f) (bp : Base G b)
    (valid : Below e G.cap) (hi : Stable G false e) (full : ∀ i, S i → e i = G.cap i)
    (run : Run G true y z k) (rest : Stable G true z) :
    z = residue e b ∧ d + k = a := by
  obtain ⟨lo, up, _, _⟩ := w.prefix bp hi full
  have low := run.lower (hi.met bp.stable) lo
  have high := run.upper hi up
  have bound := bp.greatest (high.trans valid) rest
  have ret : z = residue e b :=
    Below.antisymm (fun i => Nat.le_min.mpr ⟨high i, bound i⟩) low
  have exits := run_mass run
  rw [ret] at exits
  have eq := w.balance
  exact ⟨ret, by omega⟩

/-- A finite trace ending at live stability can include pauses and
    restricted service right up to its final step. -/
theorem Window.closed (w : Window G S (residue e b) y a d f) (bp : Base G b)
    (valid : Below e G.cap) (hi : Stable G false e) (full : ∀ i, S i → e i = G.cap i)
    (rest : Stable G true y) : y = residue e b ∧ d = a :=
  w.recover bp valid hi full .refl rest

/-- A finite recovery exists and the remaining exit count is exact. -/
theorem Window.complete (w : Window G S (residue e b) y a d f) (bp : Base G b)
    (valid : Below e G.cap) (hi : Stable G false e) (full : ∀ i, S i → e i = G.cap i) :
    d ≤ a ∧ Run G true y (residue e b) (a - d) := by
  obtain ⟨z,k,run,rest⟩ := settle_exists G true y
  obtain ⟨ret, eq⟩ := w.recover bp valid hi full run rest
  rw [← ret, show a - d = k by omega]
  exact ⟨by omega,run⟩

/-- For the greatest live stable vector, the entire vertex set is usable.
    No restrictions on the source predicate remain. -/
theorem Window.fromBase (w : Window G S b y a d f) (bp : Base G b) :
    Below b y ∧ Below y G.cap ∧ d ≤ a ∧ Run G true y b (a - d) ∧
    ∀ z k, Run G true y z k → Stable G true z → z = b ∧ d + k = a := by
  have eq : residue G.cap b = b := meet_of_ge bp.valid
  have w' : Window G S (residue G.cap b) y a d f := eq.symm ▸ w
  have hi := stable_cap G
  have full : ∀ i, S i → G.cap i = G.cap i := fun _ _ => rfl
  obtain ⟨lo, up⟩ := w.bounds bp.stable hi full (.refl _) bp.valid
  obtain ⟨le, run⟩ := w'.complete bp (.refl _) hi full
  rw [eq] at run
  refine ⟨lo, up, le, run, ?_⟩
  intro z k tail rest
  simpa only [eq] using w'.recover bp (.refl _) hi full tail rest


/-! A three-queue line with unit penalties and a live outlet at C.
The first hop occurs during an outage. Arrivals at A and C alternate,
with one pause and one successful exit before the final admission. -/
namespace Gradient

inductive Vertex | A | B | C deriving DecidableEq
open Vertex

def board (a b c : Nat) : Q Vertex
  | A => a
  | B => b
  | C => c

def line : Net Vertex where
  nodes := [A,B,C]
  distinct := by simp
  complete := by intro i; cases i <;> simp
  cap := fun _ => 8
  edge := fun i j h => ((i = A ∧ j = B) ∨ (i = B ∧ j = C)) ∧ h = 1
  positive := by rintro _ _ _ ⟨_, rfl⟩; decide
  outlet := fun i h => i = C ∧ h = 1

def outage : Net Vertex := { line with outlet := fun _ _ => False }

theorem restricted : Restriction line outage :=
  ⟨rfl, fun e => ⟨_,e,Nat.le_refl _⟩, fun off => False.elim off⟩

theorem base : Base line (board 3 2 1) := by
  constructor
  · intro i
    cases i <;> decide
  · apply stable_iff.mpr
    constructor
    · rintro i j h ⟨p,rfl⟩ _
      rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rintro _ _ _ ⟨rfl,rfl⟩
      decide
  · intro q _ st
    obtain ⟨edge, port⟩ := stable_iff.mp st
    have hc := port rfl C 1 ⟨rfl,rfl⟩
    have hb := edge B C 1 ⟨.inr ⟨rfl,rfl⟩,rfl⟩ (show q C < 8 by omega)
    have ha := edge A B 1 ⟨.inl ⟨rfl,rfl⟩,rfl⟩ (show q B < 8 by omega)
    intro i
    cases i <;> simp only [board] <;> omega

def sources (i : Vertex) := i = A ∨ i = C

theorem interleaved : Window line sources (board 3 2 1) (board 4 3 1) 3 1 1 := by
  let x := inc (board 3 2 1) A
  let y := inc (dec x A) B
  let z := inc y C
  let r := dec z C
  have hop : Step outage false x y :=
    .hop (u := A) (v := B) (h := 1) ⟨.inl ⟨rfl,rfl⟩,rfl⟩ (by decide) (by decide)
  have exit : Step line true z r :=
    .out (u := C) (h := 1) rfl ⟨rfl,rfl⟩ (by decide)
  have fin : inc r A = board 4 3 1 := by
    funext i
    cases i <;> decide
  rw [← fin]
  have tail : Window line sources r (inc r A) 1 0 0 :=
    .add (s := A) (.inl rfl) (by decide) .done
  have middle : Window line sources y (inc r A) 2 1 0 :=
    .add (s := C) (.inr rfl) (by decide) (.move exit tail)
  exact .add (s := A) (.inl rfl) (by decide) (.pause (.restricted restricted hop middle))

theorem example_recovery : ¬ Stable line false (board 4 3 1) ∧
    Run line true (board 4 3 1) (board 3 2 1) 2 ∧
    ∀ z k, Run line true (board 4 3 1) z k → Stable line true z →
      z = board 3 2 1 ∧ k = 2 := by
  obtain ⟨_, _, _, run, unique⟩ := interleaved.fromBase base
  refine ⟨?_,run,?_⟩
  · intro st
    exact st _ (.hop (u := B) (v := C) (h := 1) ⟨.inr ⟨rfl,rfl⟩,rfl⟩
      (by decide) (by decide))
  · intro z k tail rest
    obtain ⟨ret, count⟩ := unique z k tail rest
    exact ⟨ret,by omega⟩

end Gradient
end Pressure.Interruptions
