import Std

/-!
# Joint gain by one mean redraw interval

N is a common mass. S,Q,Z,B represent the live and failed probabilities,
survival and the live-report posterior, all with denominator N.
The rank, capacity increment and held rate M,D,H use any one common
rate scale. At age one, A/N represents exp(1)-1 and J/N the clipped
integral term. Prices W,P divided by N are premiums over the basic
price measured in units (q/s) z / β.
-/
namespace Routing.MultiCross

variable {N S Q Z B M D H A J W P K U : Nat}

/-- The posterior and capacity formulas imply Dβ ≤ qH. -/
theorem rank (pos : 0 < N) (cap : N*D ≤ Q*M)
    (posterior : N*B = N*S+Q*Z) (capacity : N*H = S*M+Z*D) :
    D*B ≤ Q*H := by
  have h := Nat.mul_le_mul_left S cap
  have a := congrArg (fun x => D*x) posterior
  have b := congrArg (fun x => Q*x) capacity
  apply Nat.le_of_mul_le_mul_left _ pos
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] at h a b ⊢
  omega

/-- Run a sequence of rounds with individual inclusion probabilities
pᵢ/32. The one-round bound prices gains using final closure. -/
theorem deficit {L : Nat → Nat} (n : Nat)
    (step : ∀ i, i < n → 32*L i + D ≤ 33*L (i+1)) :
    33^n*(D-L n) ≤ 32^n*D := by
  induction n with
  | zero => simp
  | succ n ih =>
    have now := step n (by omega)
    have h : 33*(D-L (n+1)) ≤ 32*(D-L n) := by omega
    calc
      _ = 33^n*(33*(D-L (n+1))) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 33^n*(32*(D-L n)) := Nat.mul_le_mul_left _ h
      _ = 32*(33^n*(D-L n)) := Nat.mul_left_comm _ _ _
      _ ≤ 32*(32^n*D) := Nat.mul_le_mul_left _ (ih fun i hi => step i (by omega))
      _ = _ := by
        rw [Nat.pow_succ]
        ac_rfl

/-- Thirty-two rounds already retain over five eighths of D in mean
outside rank. Extension with old basis labels leaves gain at least qL. -/
theorem retained {L : Nat → Nat} (d : 0 < D)
    (step : ∀ i, i < 32 → 32*L i + D ≤ 33*L (i+1))
    (extend : Q*L 32 ≤ N*K) :
    5*D < 8*L 32 ∧ 5*Q*D ≤ 8*N*K := by
  have coeff : 8*(32:Nat)^32 < 3*33^32 := by decide
  have h := Nat.mul_le_mul_left 8 (deficit 32 step)
  have t := Nat.mul_lt_mul_of_pos_right coeff d
  have cut : 8*(D-L 32) < 3*D := by
    apply Nat.lt_of_mul_lt_mul_left (a := 33^32)
    calc
      _ = 8*(33^32*(D-L 32)) := Nat.mul_left_comm _ _ _
      _ ≤ 8*(32^32*D) := h
      _ = 8*32^32*D := (Nat.mul_assoc _ _ _).symm
      _ < 3*33^32*D := t
      _ = 33^32*(3*D) := by ac_rfl
  have a : 5*D < 8*L 32 := by omega
  refine ⟨a, ?_⟩
  calc
    _ = Q*(5*D) := by ac_rfl
    _ ≤ Q*(8*L 32) := Nat.mul_le_mul_left Q (Nat.le_of_lt a)
    _ = 8*(Q*L 32) := Nat.mul_left_comm _ _ _
    _ ≤ 8*(N*K) := Nat.mul_le_mul_left _ extend
    _ = _ := (Nat.mul_assoc _ _ _).symm

/-- The restricted rate is above half the full capacity, so its
failure rate qY/s gives a strict saving at the plateau. Base is sM. -/
theorem half {Base : Nat} (mass : S+Q = N)
    (room : S*D < N*Base) (retained : 5*Q*D ≤ 8*N*K) :
    Base+D < 2*(Base+K) := by
  have h := congrArg (fun x => x*D) mass
  apply Nat.lt_of_mul_lt_mul_left (a := N)
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] at h room retained ⊢
  simp only [← Nat.mul_assoc] at h room retained ⊢
  omega

/-- At z=5q/8, exponential convexity gives the quadratic bound
2J ≤ 8/5+8q/5−2q². Its maximum is at q=2/5. -/
theorem plateau (pos : 0 < N) (bound : 5*J*N+5*Q*Q ≤ 4*N*N+4*Q*N) :
    25*J ≤ 24*N := by
  have sq : 20*Q*N ≤ 4*N*N+25*Q*Q := by
    rcases Nat.le_total (2*N) (5*Q) with le | le
    · obtain ⟨u,he⟩ := Nat.exists_eq_add_of_le le
      have a := congrArg (fun x => N*x) he
      have b := congrArg (fun x => Q*x) he
      have h := congrArg (fun x => u*x) he
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
        Nat.mul_assoc] at a b h ⊢
      simp only [← Nat.mul_assoc] at a b h ⊢
      omega
    · obtain ⟨u,he⟩ := Nat.exists_eq_add_of_le le
      have a := congrArg (fun x => N*x) he
      have b := congrArg (fun x => Q*x) he
      have h := congrArg (fun x => u*x) he
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
        Nat.mul_assoc] at a b h ⊢
      simp only [← Nat.mul_assoc] at a b h ⊢
      omega
  apply Nat.le_of_mul_le_mul_left _ pos
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at sq bound ⊢
  simp only [← Nat.mul_assoc] at sq bound ⊢
  omega

/-- The restriction has enough capacity to interpolate to H when
s ≤ 2/5. A/N > 12/7 follows from exp(1) > 19/7. -/
theorem coverage (pos : 0 < N) (mass : S+Q = N) (small : 5*S ≤ 2*N)
    (expo : 12*N < 7*A) (live : (N+A)*Z = N*N) : 8*Z < 5*Q := by
  have hn : 0 < Z := by
    have t := Nat.mul_pos pos pos
    by_cases z : Z = 0
    · rw [z, Nat.mul_zero] at live
      omega
    · omega
  have h := Nat.mul_lt_mul_of_pos_right expo hn
  have t := Nat.mul_le_mul_left N (show 3*N ≤ 5*Q by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := N)
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] at h t live ⊢
  simp only [← Nat.mul_assoc] at h t live ⊢
  omega

/-- The held premium in comparison units is s(e−1)+min(1,J_s(1)). -/
theorem held (live : 0 < S) (mass : S+Q = N) (expo : 12*N < 7*A)
    (integral : Q ≤ J) (scale : N*W = S*A+N*J) :
    N < W := by
  have h := Nat.mul_lt_mul_of_pos_left (show N < A by omega) live
  have j := Nat.mul_le_mul_left N integral
  have t := congrArg (fun x => N*x) mass
  apply Nat.lt_of_mul_lt_mul_left (a := N)
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] at h j t scale ⊢
  omega

/-- For 2/5 ≤ s ≤ 1/2 the integral gives J ≥ qe/2, hence W > 3/2. -/
theorem middle (pos : 0 < N) (mass : S+Q = N) (lower : 2*N ≤ 5*S)
    (expo : 12*N < 7*A) (integral : Q*(N+A) ≤ 2*N*J)
    (scale : N*W = S*A+N*J) : 3*N < 2*W := by
  have h := Nat.mul_lt_mul_of_pos_left expo (show 0 < N+S by omega)
  have j := Nat.mul_le_mul_left N lower
  have k := congrArg (fun x => N*x) mass
  have a := congrArg (fun x => A*x) mass
  apply Nat.lt_of_mul_lt_mul_left (a := N)
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] at h j k a scale integral ⊢
  simp only [← Nat.mul_assoc] at h j k a scale integral ⊢
  omega

/-- K is the gain of the restriction above a fixed basis. At rate H
the mixing probability is zD/K, giving P/N = (D/K−1)Dβ/H. -/
theorem restricted (d : 0 < D) (q : 0 < Q) (rate : 0 < H)
    (small : 3*N ≤ 5*Q) (bound : D*B ≤ Q*H)
    (retained : 5*Q*D ≤ 8*N*K)
    (chord : K*(H*P+B*D) = D*B*D) :
    P ≤ N := by
  have h := Nat.mul_le_mul_right (H*P+B*D) retained
  have t := congrArg (fun x => 8*N*x) chord
  have j := Nat.mul_le_mul_right (D*B) small
  have k := Nat.mul_le_mul_left N bound
  have w : 5*Q*(H*P+B*D) ≤ 8*N*B*D := by
    apply Nat.le_of_mul_le_mul_left _ d
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc] at h t ⊢
    simp only [← Nat.mul_assoc] at h t ⊢
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos q rate)
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] at j k w ⊢
  simp only [← Nat.mul_assoc] at j k w ⊢
  omega

/-- U counts additions per draw. Interpolation from the fixed basis
to the capacity search gives P/N ≤ Uβ/H. -/
theorem search (rate : 0 < H) (bound : D*B ≤ Q*H)
    (drift : S*U ≤ N*D) (chord : H*P ≤ U*B) :
    S*P ≤ N*Q := by
  have h := Nat.mul_le_mul_left S chord
  have t := Nat.mul_le_mul_right B drift
  have k := Nat.mul_le_mul_left N bound
  apply Nat.le_of_mul_le_mul_left _ rate
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at h t k ⊢
  simp only [← Nat.mul_assoc] at h t k ⊢
  omega

/-- In every bias range a queue chord at held capacity has strictly
lower price than the held bound. The restriction is used only when its
interpolation weight is feasible. -/
theorem interval {P₀ P₁ : Nat} (s : 0 < S) (q : 0 < Q) (mass : S+Q = N)
    (d : 0 < D) (rate : 0 < H) (cap : N*D ≤ Q*M)
    (posterior : N*B = N*S+Q*Z) (capacity : N*H = S*M+Z*D)
    (expo : 12*N < 7*A) (live : (N+A)*Z = N*N)
    (integral : Q ≤ J)
    (localIntegral : 2*N ≤ 5*S → S ≤ Q → Q*(N+A) ≤ 2*N*J)
    (scale : N*W = S*A+N*J)
    (retained : 5*Q*D ≤ 8*N*K)
    (restriction : 8*Z < 5*Q → K*(H*P₀+B*D) = D*B*D)
    (drift : S*U ≤ N*D) (greedy : H*P₁ ≤ U*B) :
    (8*Z < 5*Q ∧ P₀ < W) ∨ P₁ < W := by
  have pos : 0 < N := by omega
  have bound := rank pos cap posterior capacity
  have low := held s mass expo integral scale
  by_cases small : 5*S ≤ 2*N
  · have h := coverage pos mass small expo live
    exact Or.inl ⟨h, Nat.lt_of_le_of_lt
      (restricted d q rate (by omega) bound retained (restriction h)) low⟩
  right
  have h := search rate bound drift greedy
  by_cases high : Q ≤ S
  · have i := Nat.mul_le_mul_left N high
    have j := Nat.mul_lt_mul_of_pos_left low s
    rw [Nat.mul_comm N S] at i
    apply Nat.lt_of_mul_lt_mul_left (a := S)
    omega
  have hi := middle pos mass (by omega) expo (localIntegral (by omega) (by omega)) scale
  have i := Nat.mul_le_mul_left N (show 2*Q ≤ 3*S by omega)
  have j := Nat.mul_lt_mul_of_pos_left hi s
  apply Nat.lt_of_mul_lt_mul_left (a := S)
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at i j h ⊢
  simp only [← Nat.mul_assoc] at i j h ⊢
  omega

end Routing.MultiCross
