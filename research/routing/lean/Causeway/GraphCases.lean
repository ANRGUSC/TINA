import Sea.Cycles
import Sea.Paths

/-!
# Five finite graphs

For a uniform internal gap and one outlet, certify the two extrema by
bounded tests on vertices and edges. Strict growth along a tight predecessor
and strict descent along a tight successor turn these tests into walks.
No enumeration of occupancy vectors or of schedules is needed.
-/

namespace Pressure.GraphCases

structure Diagram (n : Nat) where
  cap : Q (Fin n)
  links : List (Fin n × Fin n)
  gap : Nat
  positive : 0 < gap
  port : Fin n
  threshold : Nat

variable {n : Nat} {D : Diagram n} {s : Fin n} {e b : Q (Fin n)}

def Diagram.net (D : Diagram n) : Net (Fin n) where
  nodes := List.finRange n
  distinct := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij eq
    rw [List.getElem_finRange, List.getElem_finRange] at eq
    have : i = j := congrArg Fin.val eq
    omega
  complete := by
    intro i
    apply List.mem_iff_getElem.mpr
    refine ⟨i.val, by simp, ?_⟩
    rw [List.getElem_finRange]
    rfl
  cap := D.cap
  edge := fun u v h => (u,v) ∈ D.links ∧ h = D.gap
  positive := by
    rintro _ _ _ ⟨_, rfl⟩
    exact D.positive
  outlet := fun u h => u = D.port ∧ h = D.threshold

abbrev Slopes (D : Diagram n) (q : Q (Fin n)) :=
  ∀ u v, (u,v) ∈ D.links → q v < D.cap v → q u ≤ q v + D.gap

abbrev PeakCheck (D : Diagram n) (s : Fin n) (e : Q (Fin n)) :=
  e s = D.cap s ∧ (∀ v, e v ≤ D.cap v ∧ e v ≤ D.cap s) ∧ Slopes D e ∧
  ∀ v, v = s ∨ e v = 0 ∨
    ∃ u ∈ List.finRange n, (u,v) ∈ D.links ∧ e v = min (D.cap v) (e u - D.gap)

abbrev BaseCheck (D : Diagram n) (b : Q (Fin n)) :=
  (∀ v, b v ≤ D.cap v) ∧ b D.port ≤ D.threshold ∧ Slopes D b ∧
  ∀ u, b u = D.cap u ∨ (u = D.port ∧ b u = D.threshold) ∨
    ∃ v ∈ List.finRange n, (u,v) ∈ D.links ∧ b v < D.cap v ∧ b u = b v + D.gap

theorem peak_walk (ok : PeakCheck D s e) (v : Fin n) (pos : 0 < e v) :
    SourceWalk D.net s v (e v) := by
  rcases ok.2.2.2 v with rfl | zero | ⟨u, _, edge, eq⟩
  · rw [ok.1]
    exact .start
  · omega
  · rw [eq]
    exact .hop (peak_walk ok u (by omega)) ⟨edge,rfl⟩
termination_by D.cap s - e v
decreasing_by
  have := D.positive
  have := (ok.2.1 u).2
  omega

theorem base_walk (ok : BaseCheck D b) (u : Fin n) (space : b u < D.cap u) :
    OutletWalk D.net u (b u) := by
  rcases ok.2.2.2 u with full | ⟨port, eq⟩ | ⟨v, _, edge, room, eq⟩
  · omega
  · exact .exit ⟨port,eq⟩
  · rw [eq]
    exact .hop ⟨edge,rfl⟩ (base_walk ok v room) room
termination_by b u
decreasing_by
  have := D.positive
  omega

theorem peak_of_check (ok : PeakCheck D s e) : Peak D.net s e := by
  refine ⟨fun v => (ok.2.1 v).1, ?_, ok.1, ?_⟩
  · apply stable_iff.mpr
    refine ⟨?_, by simp⟩
    rintro u v _ ⟨edge,rfl⟩
    exact ok.2.2.1 u v edge
  · intro q _ st full v
    by_cases pos : 0 < e v
    · exact (peak_walk ok v pos).bound st full
    · omega

theorem base_of_check (ok : BaseCheck D b) : Base D.net b := by
  refine ⟨ok.1, ?_, ?_⟩
  · apply stable_iff.mpr
    constructor
    · rintro u v _ ⟨edge,rfl⟩
      exact ok.2.2.1 u v edge
    · rintro _ _ _ ⟨rfl,rfl⟩
      exact ok.2.1
  · intro q valid st v
    by_cases room : b v < D.cap v
    · exact (base_walk ok v room).bound st
    · have bound : q v ≤ D.cap v := valid v
      omega

def row (xs : List Nat) : Q (Fin xs.length) := xs.get

/-- In these five cases the base is below the peak. We check this separately
so the warm start is the actual residue. Both the cold and warm counts can be
realized, and every warm episode of any offered length has the stated law. -/
structure Counts (D : Diagram n) (s : Fin n) (e b : Q (Fin n)) (c w : Nat) : Prop where
  residual : residue e b = b
  cold : Episode D.net s bot c e b c w
  repeatable : Episode D.net s b w e b w w
  warm : ∀ {k y z a d}, Episode D.net s b k y z a d →
    a = min k w ∧ (y = e ↔ w ≤ k) ∧ z = b ∧ d = a

theorem counts_of_profiles {c w : Nat} (p : Peak D.net s e) (r : Base D.net b)
    (le : ∀ v, b v ≤ e v) (size : mass D.net e = c) (gap : service D.net e b = w) :
    Counts D s e b c w := by
  have same : residue e b = b := meet_of_ge le
  have law {k y z a d} (t : Episode D.net s b k y z a d) :
      a = min k w ∧ (y = e ↔ w ≤ k) ∧ z = b ∧ d = a := by
    have t' : Episode D.net s (residue e b) k y z a d := same.symm ▸ t
    simpa only [gap, same] using t'.warm p r
  refine ⟨same, ?_, ?_, law⟩
  · obtain ⟨y,z,a,d,t⟩ := episode_exists D.net s (bot_le _) c
    obtain ⟨hy,hz,ha,hd⟩ := t.cold p r (Nat.le_of_eq size)
    rw [hy, hz, same, ha, size, hd, gap] at t
    exact t
  · obtain ⟨y,z,a,d,t⟩ := episode_exists D.net s r.valid w
    obtain ⟨ha,hy,hz,hd⟩ := law t
    rw [hy.mpr (Nat.le_refl _), hz, hd, ha, Nat.min_self] at t
    exact t

/- Two queues, both gaps equal to two. -/
def tandem : Diagram 2 := ⟨row [11,11], [(0,1)], 2, by decide, 1, 2⟩

theorem tandem_peak : Peak tandem.net 0 (row [11,9]) :=
  peak_of_check (by decide)

theorem tandem_base : Base tandem.net (row [4,2]) :=
  base_of_check (by decide)

theorem tandem_service : service tandem.net (row [11,9]) (row [4,2]) = 14 := by decide

theorem tandem_counts : Counts tandem 0 (row [11,9]) (row [4,2]) 20 14 :=
  counts_of_profiles tandem_peak tandem_base (by decide) rfl tandem_service

/- The two arms share the same receiver. -/
def diamond : Diagram 4 :=
  ⟨row [4,3,3,3], [(0,1),(0,2),(1,3),(2,3)], 1, by decide, 3, 1⟩

theorem diamond_peak : Peak diamond.net 0 (row [4,3,3,2]) :=
  peak_of_check (by decide)

theorem diamond_base : Base diamond.net (row [3,2,2,1]) :=
  base_of_check (by decide)

theorem diamond_service : service diamond.net (row [4,3,3,2]) (row [3,2,2,1]) = 4 := by decide

theorem diamond_counts : Counts diamond 0 (row [4,3,3,2]) (row [3,2,2,1]) 12 4 :=
  counts_of_profiles diamond_peak diamond_base (by decide) rfl diamond_service

/- Vertex 2 reaches the outlet through the source. -/
def cycle : Diagram 3 :=
  ⟨row [6,6,5], [(0,1),(1,2),(2,0)], 1, by decide, 1, 1⟩

theorem cycle_peak : Peak cycle.net 0 (row [6,5,4]) :=
  peak_of_check (by decide)

theorem cycle_base : Base cycle.net (row [2,1,3]) :=
  base_of_check (by decide)

theorem cycle_service : service cycle.net (row [6,5,4]) (row [2,1,3]) = 9 := by decide

theorem cycle_counts : Counts cycle 0 (row [6,5,4]) (row [2,1,3]) 15 9 :=
  counts_of_profiles cycle_peak cycle_base (by decide) rfl cycle_service

/- The two chains differ only in the middle capacity. At capacity three
the middle queue stays full. Its label cannot propagate to vertex 0. -/
def neck (middle : Nat) : Diagram 3 :=
  ⟨row [9,middle,6], [(0,1),(1,2)], 1, by decide, 2, 2⟩

theorem neck3_peak : Peak (neck 3).net 0 (row [9,3,2]) :=
  peak_of_check (by decide)

theorem neck3_base : Base (neck 3).net (row [9,3,2]) :=
  base_of_check (by decide)

theorem neck3_service : service (neck 3).net (row [9,3,2]) (row [9,3,2]) = 0 := by decide

theorem neck3_counts : Counts (neck 3) 0 (row [9,3,2]) (row [9,3,2]) 14 0 :=
  counts_of_profiles neck3_peak neck3_base (by decide) rfl neck3_service

theorem neck4_peak : Peak (neck 4).net 0 (row [9,4,3]) :=
  peak_of_check (by decide)

theorem neck4_base : Base (neck 4).net (row [4,3,2]) :=
  base_of_check (by decide)

theorem neck4_service : service (neck 4).net (row [9,4,3]) (row [4,3,2]) = 7 := by decide

theorem neck4_counts : Counts (neck 4) 0 (row [9,4,3]) (row [4,3,2]) 16 7 :=
  counts_of_profiles neck4_peak neck4_base (by decide) rfl neck4_service

end Pressure.GraphCases
