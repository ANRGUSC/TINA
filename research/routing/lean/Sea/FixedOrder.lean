import Sea.Geometry

/-!
A prescribed word of offers with exits closed. Admit whenever there is
room, settle after each admission, and refuse only at capacity. All legal
relaxations are allowed. The comparison permits the competing controller
to reorder the requests adaptively.
-/
namespace Pressure

variable {V : Type} [DecidableEq V] {G : Net V} {x y : Q V}
  {ds ks ls : List V} {a : Nat}

/-- The list contains all offers, including refusals. The final index counts
accepted units. The bounds below start from a valid internally stable x. -/
inductive FixedOrder (G : Net V) : Q V → List V → Q V → Nat → Prop
  | nil {x} : FixedOrder G x [] x 0
  | add {x z y i ds a} (first : Burst G i x 1 z 1) (tail : FixedOrder G z ds y a) :
      FixedOrder G x (i :: ds) y (a + 1)
  | refuse {x y i ds a} (full : x i = G.cap i) (tail : FixedOrder G x ds y a) :
      FixedOrder G x (i :: ds) y a

theorem fixed_order_exists (vx : Below x G.cap) (ds : List V) :
    ∃ y a, FixedOrder G x ds y a := by
  induction ds generalizing x with
  | nil => exact ⟨_, _, .nil⟩
  | cons i ds ih =>
    rcases Nat.eq_or_lt_of_le (vx i) with full | space
    · obtain ⟨_, _, p⟩ := ih vx
      exact ⟨_, _, .refuse full p⟩
    · obtain ⟨z, _, t, sz⟩ := settle_exists G false (inc x i)
      have f : Fill G i x z 1 := .add space (t.concat_fill .refl)
      obtain ⟨_, _, p⟩ := ih (f.valid vx)
      exact ⟨_, _, .add ⟨f, sz, Nat.le_refl _, .inl rfl⟩ p⟩

/-- Settled occupancies grow coordinatewise. Every source ever refused is
therefore still full at the end, even after other sources have been served. -/
theorem FixedOrder.record (p : FixedOrder G x ds y a) (vx : Below x G.cap)
    (sx : Stable G false x) :
    Below x y ∧ Below y G.cap ∧ Stable G false y ∧
    ∃ keep lose, ds.Perm (keep ++ lose) ∧ keep.length = a ∧ Input G x y keep ∧
      ∀ i ∈ lose, y i = G.cap i := by
  induction p with
  | nil => exact ⟨.refl _, vx, sx, [], [], .refl _, rfl, .refl, by simp⟩
  | @add x z y i ds a first _ ih =>
    obtain ⟨zy, vy, sy, keep, lose, order, len, run, full⟩ :=
      ih (first.fill.valid vx) first.rested
    exact ⟨(first.fill.lower sx (.refl _)).trans zy, vy, sy, i :: keep, lose,
      order.cons i, by simp [len], (Input.of_fill first.fill).append run, full⟩
  | @refuse x y i ds a full _ ih =>
    obtain ⟨xy, vy, sy, keep, lose, order, len, run, rest⟩ := ih vx sx
    refine ⟨xy, vy, sy, keep, i :: lose,
      List.perm_cons_append_cons i order, len, run, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact Nat.le_antisymm (vy j) (full ▸ xy j)
    · exact rest j h

/-- For the recorded accepted and refused lists, each admission from a
source that also suffered a refusal improves the factor-two bound by one.
The statement holds for any partition with the same count and fullness
certificate, so the lists need not be uniquely determined by the endpoint. -/
theorem FixedOrder.refined (p : FixedOrder G x ds y a) (vx : Below x G.cap)
    (sx : Stable G false x) {keep lose : List V} (split : ds.Perm (keep ++ lose))
    (count : keep.length = a) (full : ∀ i ∈ lose, y i = G.cap i)
    (order : ds.Perm (ks ++ ls)) (plan : CanServe G x ks) :
    ks.length + hits keep lose ≤ 2 * a := by
  obtain ⟨xy, vy, sy, _, _, _, len, run, _⟩ := p.record vx sx
  obtain ⟨e, ep⟩ := peak_family G
  have cap := (rank_minimum ep vx sx lose).2 y ⟨vy, sy, xy, full⟩
  have bound := rejection_bound ep vx sx order plan lose
  have allLost : hits lose lose = lose.length := by
    unfold hits
    rw [List.filter_eq_self.mpr (fun _ h => decide_eq_true h)]
  rw [hits_perm split, hits_append, allLost] at bound
  have size := (split.symm.trans order).length_eq
  rw [List.length_append, List.length_append] at size
  have gain := run.mass_eq
  omega

/-- A competitor can gain at most the rank of the refused sources.
That rank is bounded by the actual mass gain of this fixed execution. -/
theorem FixedOrder.half (p : FixedOrder G x ds y a) (vx : Below x G.cap)
    (sx : Stable G false x) (order : ds.Perm (ks ++ ls)) (plan : CanServe G x ks) :
    ks.length ≤ 2 * a := by
  obtain ⟨_, _, _, _, _, split, len, _, full⟩ := p.record vx sx
  have strong := p.refined vx sx split len full order plan
  omega

/-- Starting at the live base transfers the admission guarantee to total
departures on complete recovery. Packet identity is not tracked. -/
theorem FixedOrder.release (p : FixedOrder G x ds y a) (bp : Base G x) :
    Run G true y x a ∧
    ∀ z k, Run G true y z k → Stable G true z → z = x ∧ k = a := by
  obtain ⟨_, _, _, keep, _, _, len, run, _⟩ := p.record bp.valid bp.stable.internal
  rw [← len]
  exact run.release bp

namespace Fork

inductive Vertex | A | B | C deriving DecidableEq
open Vertex

def board (a b c : Nat) : Q Vertex
  | A => a
  | B => b
  | C => c

def start := board 1 0 0

def fork : Net Vertex where
  nodes := [A, B, C]
  distinct := by simp
  complete := by intro i; cases i <;> simp
  cap := board 2 1 1
  edge := fun i j h => i = A ∧ (j = B ∨ j = C) ∧ h = 1
  positive := by rintro _ _ _ ⟨_, _, rfl⟩; decide
  outlet := fun i h => h = start i

private theorem settled (b c : Nat) : Stable fork false (board 1 b c) := by
  apply stable_iff.mpr
  refine ⟨?_, by simp⟩
  rintro i j h ⟨rfl, _, rfl⟩ _
  change 1 ≤ board 1 b c j + 1
  omega

theorem base : Base fork start := by
  refine ⟨by intro i; cases i <;> decide, stable_iff.mpr ⟨(stable_iff.mp (settled 0 0)).1,
    ?_⟩, ?_⟩
  · rintro _ _ _ rfl
    exact Nat.le_refl _
  · intro q _ st i
    exact (stable_iff.mp st).2 rfl i (start i) rfl

/-- Sending A first allows a move to B which blocks the second offer.
Sending B first leaves C as the only possible destination for A. -/
theorem sharp :
    FixedOrder fork start [A, B] (board 1 1 0) 1 ∧
    FixedOrder fork start [B, A] (board 1 1 1) 2 ∧ CanServe fork start [A, B] := by
  have left : Fill fork A start (board 1 1 0) 1 := by
    have eq : inc (dec (inc start A) A) B = board 1 1 0 := by
      funext i; cases i <;> rfl
    rw [← eq]
    exact .add (by decide) (.move (.hop (u := A) (v := B) (h := 1)
      ⟨rfl, .inl rfl, rfl⟩ (by decide) (by decide)) .refl)
  have localB : Fill fork B start (board 1 1 0) 1 := by
    have eq : inc start B = board 1 1 0 := by funext i; cases i <;> rfl
    rw [← eq]
    exact .add (by decide) .refl
  have right : Fill fork A (board 1 1 0) (board 1 1 1) 1 := by
    have eq : inc (dec (inc (board 1 1 0) A) A) C = board 1 1 1 := by
      funext i; cases i <;> rfl
    rw [← eq]
    exact .add (by decide) (.move (.hop (u := A) (v := C) (h := 1)
      ⟨rfl, .inr rfl, rfl⟩ (by decide) (by decide)) .refl)
  refine ⟨.add ⟨left, settled 1 0, Nat.le_refl _, .inl rfl⟩ (.refuse (by decide) .nil),
    .add ⟨localB, settled 1 0, Nat.le_refl _, .inl rfl⟩
      (.add ⟨right, settled 1 1, Nat.le_refl _, .inl rfl⟩ .nil), ?_⟩
  obtain ⟨_, ep⟩ := peak_family fork
  have run : Input fork start (board 1 1 1) [B, A] :=
    (Input.of_fill localB).append (Input.of_fill right)
  exact (robust_iff ep base.valid base.stable.internal _).mpr
    (run.necessary ep base.valid base.stable.internal (.swap _ _ _))

end Fork
end Pressure
