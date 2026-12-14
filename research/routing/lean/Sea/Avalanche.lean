import Sea.Monotone
import Sea.Distance

/-!
# An unbounded service gain from one relay slot

There is one route from the source through the relay to the exit.
Both penalties are one. With one slot the relay can be full while its exit
gate stays shut. With two slots its stable live occupancy is at most one,
so the source must also satisfy the pressure bound.
-/

namespace Pressure.Avalanche

inductive Node where
  | source
  | relay
  deriving DecidableEq

open Node

def pair (N k : Nat) : Q Node
  | source => N
  | relay => k

def net (N k : Nat) : Net Node where
  nodes := [source, relay]
  distinct := by decide
  complete := by intro i; cases i <;> simp
  cap := pair N k
  edge := fun u v h => u = source ∧ v = relay ∧ h = 1
  positive := by rintro _ _ _ ⟨_,_,rfl⟩; decide
  outlet := fun u h => u = relay ∧ h = 1

variable {N k n a d : Nat} {y z : Q Node}

theorem one_slot (N : Nat) :
    Expansion (net N 1) (net N 2) ∧
    (net N 2).cap = inc (net N 1).cap relay ∧
    (net N 2).edge = (net N 1).edge ∧ (net N 2).outlet = (net N 1).outlet ∧
    mass (net N 2) (net N 2).cap = mass (net N 1) (net N 1).cap + 1 := by
  refine ⟨⟨?_, fun h => ⟨_, h, Nat.le_refl _⟩, fun h => ⟨_, h, Nat.le_refl _⟩⟩,
    ?_, rfl, rfl, ?_⟩
  · intro i
    cases i <;> simp [net, pair]
  · funext i
    cases i <;> simp [net, pair, inc]
  · simp [net, mass, pair]

theorem peak (h : k + 1 ≤ N) : Peak (net N k) source (pair N k) := by
  refine ⟨.refl _, stable_cap _, rfl, ?_⟩
  intro q _ stable full i
  cases i with
  | source => exact Nat.le_of_eq full.symm
  | relay =>
    have bound := stable.edge_bound (u := source) (v := relay) (h := 1) ⟨rfl,rfl,rfl⟩
    rw [full] at bound
    simp only [net, pair] at bound ⊢
    omega

theorem base_one (N : Nat) : Base (net N 1) (pair N 1) := by
  refine ⟨.refl _, ?_, fun valid _ => valid⟩
  apply stable_iff.mpr
  refine ⟨(stable_iff.mp (stable_cap (net N 1))).1, ?_⟩
  rintro _ _ _ ⟨rfl,rfl⟩
  exact Nat.le_refl _

theorem base_two (hN : 3 ≤ N) : Base (net N 2) (pair 2 1) := by
  constructor
  · intro i
    cases i <;> simp [net, pair] <;> omega
  · apply stable_iff.mpr
    constructor
    · rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
      exact Nat.le_refl _
    · rintro _ _ _ ⟨rfl,rfl⟩
      exact Nat.le_refl _
  · intro q _ stable i
    have tail : OutletWalk (net N 2) relay 1 := .exit ⟨rfl,rfl⟩
    have path : OutletWalk (net N 2) source 2 :=
      .hop (h := 1) ⟨rfl,rfl,rfl⟩ tail (Nat.lt_succ_self 1)
    cases i with
    | source => exact path.bound stable
    | relay => exact tail.bound stable

theorem service_gain (hN : 3 ≤ N) :
    Peak (net N 1) source (pair N 1) ∧ Base (net N 1) (pair N 1) ∧
    Peak (net N 2) source (pair N 2) ∧ Base (net N 2) (pair 2 1) ∧
    service (net N 1) (pair N 1) (pair N 1) = 0 ∧
    service (net N 2) (pair N 2) (pair 2 1) = N - 1 := by
  refine ⟨peak (by omega), base_one N, peak hN, base_two hN, ?_⟩
  simp [service_mass, mass, net, pair]
  omega

/-- Both warm states are reachable under the same initial conditions.
The first burst starts empty with N+2 offers on each graph. -/
theorem cold_pair (hN : 3 ≤ N) :
    Episode (net N 1) source bot (N+2) (pair N 1) (pair N 1) (N+1) 0 ∧
    Episode (net N 2) source bot (N+2) (pair N 2) (pair 2 1) (N+2) (N-1) := by
  obtain ⟨ep,bp,fp,cp,zero,size⟩ := service_gain hN
  obtain ⟨y₁,z₁,a₁,d₁,t₁⟩ := episode_exists (net N 1) source (bot_le _) (N+2)
  obtain ⟨y₂,z₂,a₂,d₂,t₂⟩ := episode_exists (net N 2) source (bot_le _) (N+2)
  have amount (k : Nat) : mass (net N k) (pair N k) = N + k := by simp [mass, net, pair]
  obtain ⟨y,z,a,d⟩ := t₁.cold ep bp (by rw [amount]; omega)
  obtain ⟨y',z',a',d'⟩ := t₂.cold fp cp (by rw [amount]; omega)
  have eq : residue (pair N 1) (pair N 1) = pair N 1 := meet_of_ge bp.valid
  have eq' : residue (pair N 2) (pair 2 1) = pair 2 1 := meet_of_ge cp.valid
  rw [y,z,a,d,amount,zero,eq] at t₁
  rw [y',z',a',d',amount,size,eq'] at t₂
  exact ⟨t₁,t₂⟩

theorem warm_one (hN : 3 ≤ N) (t : Episode (net N 1) source (pair N 1) n y z a d) :
    a = 0 ∧ d = 0 ∧ z = pair N 1 := by
  obtain ⟨ep,bp,_,_,zero,_⟩ := service_gain hN
  have eq : residue (pair N 1) (pair N 1) = pair N 1 := meet_of_ge (.refl _)
  rw [← eq] at t
  obtain ⟨ha,_,hz,hd⟩ := t.warm ep bp
  rw [zero, Nat.min_zero] at ha
  exact ⟨ha, hd.trans ha, hz.trans eq⟩

theorem warm_two (hN : 3 ≤ N) (t : Episode (net N 2) source (pair 2 1) n y z a d) :
    a = min n (N-1) ∧ d = min n (N-1) ∧ z = pair 2 1 := by
  obtain ⟨_,_,ep,bp,_,size⟩ := service_gain hN
  have eq : residue (pair N 2) (pair 2 1) = pair 2 1 := meet_of_ge bp.valid
  rw [← eq] at t
  obtain ⟨ha,_,hz,hd⟩ := t.warm ep bp
  rw [size] at ha
  exact ⟨ha, hd.trans ha, hz.trans eq⟩

/-- The same offer count on the two warmed networks witnesses arbitrarily
large gains in delivered packets. Both executions exist and return to
their respective starting states. -/
theorem unbounded (M : Nat) :
    ∃ N n y₁ y₂, 3 ≤ N ∧ M < n ∧
      Episode (net N 1) source (pair N 1) n y₁ (pair N 1) 0 0 ∧
      Episode (net N 2) source (pair 2 1) n y₂ (pair 2 1) n n := by
  let N := M + 3
  have hN : 3 ≤ N := by unfold N; omega
  obtain ⟨y₁,z₁,a₁,d₁,t₁⟩ := episode_exists _ source (base_one N).valid (N-1)
  obtain ⟨y₂,z₂,a₂,d₂,t₂⟩ := episode_exists _ source (base_two hN).valid (N-1)
  obtain ⟨ha,hd,hz⟩ := warm_one hN t₁
  obtain ⟨ha',hd',hz'⟩ := warm_two hN t₂
  rw [ha,hd,hz] at t₁
  rw [ha',hd',hz',Nat.min_self] at t₂
  exact ⟨N,N-1,y₁,y₂,hN,by unfold N; omega,t₁,t₂⟩

/-! ## A failed extension of the uniform-capacity formula -/

private theorem unique_cost {P : Nat → Prop} {m : Nat} (existsCost : P m)
    (unique : ∀ t, P t → t = m) : shortestCost P = some m := by
  have spec := shortestCost_spec P
  cases h : shortestCost P with
  | none => exact ((shortestCost_none P).mp h ⟨m,existsCost⟩).elim
  | some t =>
    rw [h] at spec
    exact congrArg some (unique t spec.1)

/-- The ordinary through-distance is two at each vertex for every choice
of capacities. These costs ignore the receiving queue's space test. -/
theorem through_two (N k : Nat) (i : Node) :
    throughDistance (net N k) source i = some 2 := by
  have forward : fromDistance (net N k) source i = some (pair 0 1 i) := by
    apply unique_cost
    · cases i with
      | source => exact .start
      | relay => exact .hop (h := 1) .start ⟨rfl,rfl,rfl⟩
    · intro t w
      induction w with
      | start => rfl
      | hop _ edge ih =>
        obtain ⟨rfl,rfl,rfl⟩ := edge
        rw [ih]
        rfl
  have backward : exitDistance (net N k) i = some (pair 2 1 i) := by
    clear forward
    apply unique_cost
    · have tail : OutletCost (net N k).edge (net N k).outlet relay 1 := .exit ⟨rfl,rfl⟩
      cases i with
      | source => exact .hop (h := 1) ⟨rfl,rfl,rfl⟩ tail
      | relay => exact tail
    · intro t w
      induction w with
      | exit port =>
        obtain ⟨rfl,rfl⟩ := port
        rfl
      | hop edge _ ih =>
        obtain ⟨rfl,rfl,rfl⟩ := edge
        rw [ih]
        rfl
  rw [throughDistance, forward, backward]
  cases i <;> rfl

/-- Substitute each vertex's own capacity for the common C in
service_uniform. This expression misses the entire change in service. -/
noncomputable def localSlack (G : Net Node) :=
  mass G (fun v => uniformSlack (G.cap v) (throughDistance G source v))

theorem local_prediction (N k : Nat) :
    localSlack (net N k) = (N - 2) + (k - 2) := by
  unfold localSlack
  simp only [through_two, uniformSlack]
  simp [mass, net, pair]

/-- The same substitution overestimates service before the expansion and
underestimates it after the expansion. -/
theorem distance_counterexample (hN : 3 ≤ N) :
    localSlack (net N 1) = N - 2 ∧ localSlack (net N 2) = N - 2 ∧
    service (net N 1) (pair N 1) (pair N 1) < localSlack (net N 1) ∧
    localSlack (net N 2) < service (net N 2) (pair N 2) (pair 2 1) := by
  obtain ⟨_,_,_,_,old,new⟩ := service_gain hN
  rw [local_prediction, local_prediction, old, new]
  omega

end Pressure.Avalanche
