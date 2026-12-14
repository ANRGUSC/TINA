import Sea.Deficit
import Sea.Distance
import Sea.Interruptions

/-! Connect the path distances, exact admission region and optimal
number of data deliveries in one complete recovery. No identity or
latency claim about the packets in the residual queues is implied. -/
namespace Pressure
variable {V : Type} [DecidableEq V] {G : Net V} {x y b : Q V}
  {e : V → Q V} {ds : List V} {C : Nat}

theorem Input.window (p : Input G x y ds) :
    Interruptions.Window G (fun _ => True) x y ds.length 0 0 := by
  induction p with
  | refl => exact .done
  | add space _ ih => exact .add trivial space ih
  | move step _ ih =>
    rcases step_mass_cases step with same | ⟨bad,_⟩
    · have live := (Interruptions.Restriction.legal
        (G:=G) (H:=G) ⟨rfl,fun h => ⟨_,h,Nat.le_refl _⟩,fun h => ⟨_,h,Nat.le_refl _⟩⟩ step)
      have w := Interruptions.Window.move live ih
      rw [same,Nat.sub_self] at w
      exact w
    · cases bad

theorem Input.release (p : Input G b y ds) (bp : Base G b) :
    Run G true y b ds.length ∧
    ∀ z k, Run G true y z k → Stable G true z → z = b ∧ k = ds.length := by
  obtain ⟨_,_,_,run,all⟩ := p.window.fromBase bp
  simpa using And.intro run all

/-- A sum of coverage counts. A cell shared by many sources is counted
only once, through the maximum of the individual contributions. -/
def bestAt (g : V → Q V) (v : V) : List V → Nat
  | [] => 0
  | i :: S => max (bestAt g v S) (g i v)

omit [DecidableEq V] in
theorem coverage (G : Net V) (x : Q V) (e : V → Q V) (S : List V) :
    rank G x e S = mass G (fun v => bestAt (fun i j => e i j - x j) v S) := by
  have le := le_cover x e S
  have eq : rank G x e S = service G (cover x e S) x := by
    rw [rank,service,residue,meet_of_ge le]
  rw [eq,service_mass]
  apply congrArg (mass G)
  funext v
  clear le eq
  induction S with
  | nil => simp [cover,bestAt]
  | cons i S ih => simp only [cover,bestAt,join]; omega

noncomputable def distanceRank (G : Net V) (C : Nat) (S : List V) :=
  mass G (fun v => bestAt (fun i j => uniformSlack C (throughDistance G i j)) v S)

theorem geometric_rank (ep : ∀ v, Peak G v (e v)) (bp : Base G b)
    (uniform : ∀ i, G.cap i = C) :
    rank G b e = distanceRank G C := by
  have eq : (fun i j => e i j - b j) =
      (fun i j => uniformSlack C (throughDistance G i j)) :=
    funext fun i => funext fun j => uniform_contribution (ep i) bp uniform j
  funext S
  rw [coverage,eq]
  rfl

/-- No existential path labels or externally supplied peak witnesses
appear in the statement of the uniform-capacity test. -/
theorem geometry_iff (bp : Base G b) (uniform : ∀ i, G.cap i = C) (ds : List V) :
    (∃ y js, Input G b y js ∧ ds.Perm js) ↔
      ∀ S, hits ds S ≤ distanceRank G C S := by
  obtain ⟨e,ep⟩ := peak_family G
  rw [admission_iff ep bp.valid bp.stable.internal,geometric_rank ep bp uniform]
  rfl

theorem geometry_robust (bp : Base G b) (uniform : ∀ i, G.cap i = C) (ds : List V) :
    CanServe G b ds ↔ ∀ S, hits ds S ≤ distanceRank G C S := by
  obtain ⟨e,ep⟩ := peak_family G
  rw [robust_iff ep bp.valid bp.stable.internal,geometric_rank ep bp uniform]
  rfl

/-- The certificate includes the worst subset, an adaptive plan, actual
admissions and tail rejections, and the recovery back to b. -/
theorem warm_optimum (ep : ∀ v, Peak G v (e v)) (bp : Base G b) (ds : List V) :
    ∃ keep lose S js y, ds.Perm (keep ++ lose) ∧ CanServe G b keep ∧
      hits ds S = rank G b e S + lose.length ∧
      (∀ U, hits ds U - rank G b e U ≤ lose.length) ∧
      Input G b y js ∧ keep.Perm js ∧ Stable G false y ∧
      (∀ i ∈ lose, Burst G i y 1 y 0) ∧ Run G true y b keep.length ∧
      (∀ q k, Run G true y q k → Stable G true q → q = b ∧ k + lose.length = ds.length) := by
  obtain ⟨keep,lose,S,order,plan,tight,all,opt⟩ :=
    minimum_rejection ep bp.valid bp.stable.internal ds
  obtain ⟨y,js,run,perm,st,refuse⟩ :=
    optimal_tail_drop ep bp.valid bp.stable.internal order plan opt
  obtain ⟨recover,always⟩ := run.release bp
  rw [← perm.length_eq] at recover
  refine ⟨keep,lose,S,js,y,order,plan,tight,all,run,perm,st,refuse,recover,?_⟩
  intro q k r sq
  obtain ⟨ret,num⟩ := always q k r sq
  have len := order.length_eq
  rw [List.length_append, perm.length_eq] at len
  exact ⟨ret,by omega⟩

end Pressure
