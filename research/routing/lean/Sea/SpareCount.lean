import Std

/-!
# One spare relay, counted after each slot

All expectation denominators are cleared at a common scale. S,Q are the
live and blocked weights. U/V is the probability that all m+1 labels work.
There are k+1 slots per epoch. X counts ever-tested labels and M counts
the m matching positions per slot. Keep X and M separate so an idle
policy with X < M is included without truncating the signed excess.
-/

namespace Routing.SpareCount

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

private theorem append (f : Nat → Nat) (n : Nat) :
    total f (n+1) = total f n + f n := rfl

/-- A marked but untested label is live since every resident retries.
On an all-live copy all queues start empty. The two indicators record
a full set of marks and a full set of tests in the current slot. -/
theorem slot {m X tests B draw : Nat} {alive : Bool}
    (size : X ≤ m+1) (retry : X = tests+B)
    (clear : alive = true → draw = 0 → tests ≤ m) :
    let L := if X = m+1 then 1 else 0
    let W := if tests = m+1 then 1 else 0
    let A := if alive then L else 0
    X ≤ m+L ∧ L ≤ B+W ∧ A ≤ B+draw := by
  cases alive <;> by_cases h : draw = 0 <;> simp [h] at clear ⊢ <;>
    split <;> split <;> omega

/-- Combine the opener with the k remaining slots. L₀ and L₁ count
full marks at the beginning (after service) and end. Tail live losses
in excess of the all-live charge are retained as extra. -/
theorem epoch {k L₀ L₁ W D B₀ A₀ : Nat} {l a o e : Nat → Nat}
    (first : L₀ ≤ B₀+W) (reset : A₀ ≤ B₀+D)
    (tail : ∀ i, i < k → l i ≤ L₁ ∧ A₀ ≤ a i ∧ a i + e i ≤ o i) :
    let L := L₀ + total l k
    let A := A₀ + total a k
    let B := B₀ + total o k
    A ≤ B+D ∧
    k*A + L + (k+1)*total e k + k*L₀ ≤ (k+1)*(B+W) + k*L₁ := by
  have agg : total l k ≤ k*L₁ ∧ k*A₀ ≤ total a k ∧
      total a k + total e k ≤ total o k := by
    induction k with
    | zero => simp [total]
    | succ n ih =>
      have old := ih (fun i hi => tail i (by omega))
      have last := tail n (by omega)
      simp only [total, Nat.succ_mul]
      omega
  have loss := Nat.mul_le_mul_left k agg.2.2
  have openLoss := Nat.mul_le_mul_left k first
  dsimp only
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at loss openLoss ⊢
  omega

/-- Sum a horizon of n+1 epochs. Between epochs, a full mark set can
disappear only on a draw. The last set costs at most the mass of the
initial draw. W and e include the factor k+1 where indicated. -/
theorem epochs {n k : Nat} {L₀ L₁ W D B A L e : Nat → Nat}
    (localBound : ∀ i, i ≤ n →
      A i ≤ B i + D i ∧
      k*A i + L i + (k+1)*e i + k*L₀ i ≤ (k+1)*(B i+W i) + k*L₁ i)
    (persist : ∀ i, i < n → L₁ i ≤ L₀ (i+1) + D (i+1))
    (last : L₁ n ≤ D 0) :
    total A (n+1) ≤ total B (n+1) + total D (n+1) ∧
    k*total A (n+1) + total L (n+1) + (k+1)*total e (n+1) ≤
      (k+1)*total B (n+1) + (k+1)*total W (n+1) + k*total D (n+1) := by
  have acc :
      total A (n+1) ≤ total B (n+1) + total D (n+1) ∧
      k*total A (n+1) + total L (n+1) + (k+1)*total e (n+1) + k*D 0 ≤
        (k+1)*total B (n+1) + (k+1)*total W (n+1) + k*total D (n+1) + k*L₁ n := by
    clear last
    induction n with
    | zero =>
      have bound := localBound 0 (by omega)
      simp only [total, Nat.zero_add, Nat.mul_add] at bound ⊢
      omega
    | succ n ih =>
      have old := ih (fun i hi => localBound i (by omega)) (fun i hi => persist i (by omega))
      have bound := localBound (n+1) (by omega)
      have link := Nat.mul_le_mul_left k (persist n (by omega))
      rw [append A (n+1), append B (n+1), append D (n+1), append L (n+1),
        append e (n+1), append W (n+1)]
      simp only [Nat.mul_add] at bound link ⊢
      omega
  have endCost := Nat.mul_le_mul_left k last
  omega

/-- z is the expectation of the first-slot full-test indicator carried
forward from the latest draw. P and R are copy and redraw weights.
The recurrence uses that the opener precedes the innovation. -/
theorem telescope {n P R : Nat} {w z : Nat → Nat}
    (start : z 0 = w 0)
    (step : ∀ i, i < n → (P+R)*z (i+1) = P*z i + R*w (i+1)) :
    R*total w (n+1) + P*z 0 = R*total z (n+1) + P*z n := by
  induction n with
  | zero => simp [total, start]
  | succ n ih =>
    have old := ih (fun i hi => step i (by omega))
    have last := step n (by omega)
    rw [Nat.add_mul] at last
    rw [append w (n+1), append z (n+1), Nat.mul_add, Nat.mul_add]
    omega

/-- All m+1 tests at the latest draw ensure all m+1 marks thereafter.
Even if no more tests are made, an all-live draw contributes in every
slot of that epoch and all its copies. The finite allowance δ satisfies
R δ ≥ b P mass. -/
theorem opener {n b P R U V mass δ : Nat} {w z A : Nat → Nat}
    (fresh : 0 < R) (start : z 0 = w 0)
    (step : ∀ i, i < n → (P+R)*z (i+1) = P*z i + R*w (i+1))
    (live : ∀ i, i ≤ n → U*b*z i ≤ V*A i)
    (last : z n ≤ mass) (allow : b*P*mass ≤ R*δ) :
    U*(b*total w (n+1)) ≤ V*total A (n+1) + U*δ := by
  have acc : U*b*total z (n+1) ≤ V*total A (n+1) := by
    clear last step
    induction n with
    | zero => simpa [total] using live 0 (by omega)
    | succ n ih =>
      have old := ih (fun i hi => live i (by omega))
      have bound := live (n+1) (by omega)
      rw [append z (n+1), append A (n+1), Nat.mul_add, Nat.mul_add]
      omega
  have tel := congrArg (fun x => U*b*x) (telescope start step)
  have h := Nat.mul_le_mul_left R acc
  have g := Nat.mul_le_mul_left (U*b*P) last
  have j := Nat.mul_le_mul_left U allow
  apply Nat.le_of_mul_le_mul_left _ fresh
  simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at tel h g j ⊢
  omega

/-- The three finite count inequalities after summing. W is b times
the sum of first-slot full-test indicators. D counts draws, including
the initial draw. e is b times the sum of excess tail omissions. -/
structure Counts (k U V X M L A B W D δ e : Nat) : Prop where
  size : X ≤ M+L
  allLive : A ≤ B+D
  charge : k*A+L+e ≤ (k+1)*B+W+k*D
  first : U*W ≤ V*A+U*δ

/-- Assemble the count record for an arbitrary finite horizon. The
first premise is the one-slot size bound summed over the horizon.
The local premise is the conclusion of epoch. -/
theorem collect {n k U V P R X M δ : Nat} {L₀ L₁ W D B A L e z : Nat → Nat}
    (size : X ≤ M+total L (n+1))
    (localBound : ∀ i, i ≤ n →
      A i ≤ B i + D i ∧
      k*A i + L i + (k+1)*e i + k*L₀ i ≤ (k+1)*(B i+W i) + k*L₁ i)
    (persist : ∀ i, i < n → L₁ i ≤ L₀ (i+1) + D (i+1))
    (last : L₁ n ≤ D 0)
    (fresh : 0 < R) (start : z 0 = W 0)
    (step : ∀ i, i < n → (P+R)*z (i+1) = P*z i + R*W (i+1))
    (live : ∀ i, i ≤ n → U*(k+1)*z i ≤ V*A i)
    (endZ : z n ≤ D 0) (allow : (k+1)*P*D 0 ≤ R*δ) :
    Counts k U V X M (total L (n+1)) (total A (n+1)) (total B (n+1))
      ((k+1)*total W (n+1)) (total D (n+1)) δ ((k+1)*total e (n+1)) := by
  obtain ⟨alive, charge⟩ := epochs localBound persist last
  exact ⟨size, alive, charge, opener fresh start step live endZ allow⟩

/-- Short epochs, including the breakpoint. This retains every
additional tail omission as a loss and charges each draw only once. -/
theorem short {k U V X M L A B W D δ e : Nat}
    (data : Counts k U V X M L A B W D δ e) (small : k*U ≤ V) :
    U*X + U*e ≤ U*M + (U+V)*B + (V*D+U*δ) := by
  obtain ⟨size, allLive, charge, first⟩ := data
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le small
  rw [hz] at first ⊢
  have hi := Nat.mul_le_mul_left z allLive
  have lo := Nat.mul_le_mul_left U charge
  have excess := Nat.mul_le_mul_left U size
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm,
    Nat.mul_left_comm, Nat.mul_assoc] at first hi lo excess ⊢
  omega

/-- For long epochs write K = (b-1)U - V and t = V A / U. -/
theorem long {k U V X M L A B W D δ e K t : Nat}
    (data : Counts k U V X M L A B W D δ e) (pos : 0 < U)
    (large : k*U = V+K) (scale : V*A = U*t) :
    V*X + K*t + V*e ≤ V*M + V*(k+1)*B + V*(k*D+δ) := by
  obtain ⟨size, _, charge, first⟩ := data
  have wall : W ≤ t+δ := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_add, ← scale]
    exact first
  have bound := Nat.mul_le_mul_left V charge
  have excess := Nat.mul_le_mul_left V size
  have lhs : V*(k*A) = V*t+K*t := by
    rw [Nat.mul_left_comm, scale, ← Nat.mul_assoc, large, Nat.add_mul]
  have h := Nat.mul_le_mul_left V wall
  simp only [Nat.mul_add, lhs, Nat.mul_assoc, Nat.add_mul, Nat.mul_one, Nat.one_mul] at h excess bound ⊢
  omega

/-- A generic constraint on excess marks gives a supporting line.
The constraint is allowed a separate error and a return of d units
per extra omission. K d ≤ V c allows us to pay that return. -/
theorem line {X M B b K V t e a c d Z err₁ err₂ : Nat}
    (charge : V*X + K*t + V*e ≤ V*M + V*b*B + err₁)
    (marks : Z*X ≤ Z*M + a + c*t + d*e + err₂)
    (pay : K*d ≤ V*c) :
    (V*c+K*Z)*X ≤ (V*c+K*Z)*M + (V*b*c)*B + (K*(a+err₂)+c*err₁) := by
  have i := Nat.mul_le_mul_left c charge
  have j := Nat.mul_le_mul_left K marks
  have f := Nat.mul_le_mul_right e pay
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] at i j f ⊢
  omega

/-- The first long-epoch line drops two nonnegative charges. -/
theorem longFirst {X M B b K V t e err : Nat}
    (charge : V*X + K*t + V*e ≤ V*M + V*b*B + V*err) (pos : 0 < V) :
    X ≤ M + b*B + err := by
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
  omega

/-- If the marks are incomplete, the all-live event requires a chosen
unmarked label to be live. C indexes histories with missing marks,
Z counts all-live outcomes there, and G counts the chosen live labels. -/
theorem hidden {n S Q H L A h : Nat} {C Z G : Nat → Nat}
    (split : H = L + total C n) (full : h = A + total Z n)
    (blind : ∀ i, i < n → (S+Q)*G i = S*C i ∧ Z i ≤ G i) :
    S*L + (S+Q)*h ≤ S*H + (S+Q)*A := by
  have missing : (S+Q)*total Z n ≤ S*total C n := by
    clear split full
    induction n with
    | zero => simp [total]
    | succ n ih =>
      have old := ih (fun i hi => blind i (by omega))
      have now := blind n (by omega)
      have bound := Nat.mul_le_mul_left (S+Q) now.2
      simp only [total, Nat.mul_add]
      omega
  rw [split, full]
  simp only [Nat.mul_add]
  omega

/-- Last long-epoch line from the hidden-label bound. h counts all-live
slots. The offset a = S H - (S+Q)h is nonnegative. -/
theorem longLast {X M L A S Q H h a U V t K e b B err : Nat}
    (charge : V*X + K*t + V*e ≤ V*M + V*b*B + V*err)
    (size : X ≤ M+L) (miss : S*L+(S+Q)*h ≤ S*H+(S+Q)*A)
    (gap : S*H = (S+Q)*h+a) (scale : V*A = U*t) (pos : 0 < V) :
    ((S+Q)*U+K*S)*X ≤ ((S+Q)*U+K*S)*M +
      (b*(S+Q)*U)*B + (K*a+(S+Q)*U*err) := by
  have marks : (V*S)*X ≤ (V*S)*M + V*a + ((S+Q)*U)*t + 0*e + 0 := by
    have hi := Nat.mul_le_mul_left S size
    rw [Nat.mul_add] at hi
    have h₁ : S*X ≤ S*M + a + (S+Q)*A := by omega
    have h₂ := Nat.mul_le_mul_left V h₁
    simpa only [Nat.mul_add, Nat.mul_assoc, Nat.zero_mul, Nat.add_zero,
      Nat.mul_left_comm V (S+Q), scale] using h₂
  have result := line charge marks (by simp)
  apply Nat.le_of_mul_le_mul_left _ pos
  simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc,
    Nat.add_zero] using result

/-- Y includes final recovery R. F is failed exits and J rejected
first hops. X counts marks after the slot and includes B. -/
structure Ledger (S Q X B Y F R J T : Nat) : Prop where
  live : (S+Q)*(Y+B) = S*X + (S+Q)*R
  dead : (S+Q)*F = Q*X
  cost : T = 2*Y+F+J

/-- Aggregate conditional means on unmarked labels. D is the count of
all label/slot pairs, G successful exits before recovery. -/
theorem ledger {S Q X B Y F R J T D G n : Nat} {unmarked live : Nat → Nat}
    (split : D = X + total unmarked n)
    (marginal : (S+Q)*(G+B+total live n) = S*D)
    (blind : ∀ i, i < n → (S+Q)*live i = S*unmarked i)
    (retry : X = G+B+F) (drain : Y = G+R) (cost : T = 2*Y+F+J) :
    Ledger S Q X B Y F R J T := by
  have unseen : (S+Q)*total live n = S*total unmarked n := by
    clear split marginal
    induction n with
    | zero => simp [total]
    | succ n ih =>
      have old := ih (fun i hi => blind i (by omega))
      simp only [total, Nat.mul_add, old, blind n (by omega)]
  rw [split, Nat.mul_add (S+Q), unseen, Nat.mul_add S X] at marginal
  have mean : (S+Q)*(G+B) = S*X := by omega
  refine ⟨?_, ?_, cost⟩
  · rw [drain]
    simp only [Nat.mul_add] at mean ⊢
    omega
  · rw [retry] at mean ⊢
    simp only [Nat.mul_add, Nat.add_mul] at mean ⊢
    omega

/-- The same missing-label count bounds deliveries for every epoch
length. The draw and terminal allowances remain explicit. -/
theorem capacity {S Q X B Y F R J T L M H h A D : Nat}
    (data : Ledger S Q X B Y F R J T) (size : X ≤ M+L)
    (miss : S*L+(S+Q)*h ≤ S*H+(S+Q)*A) (alive : A ≤ B+D) :
    (S+Q)*(Y+h) ≤ S*(M+H)+(S+Q)*(R+D) := by
  have mean := data.live
  have hi := Nat.mul_le_mul_left S size
  have lo := Nat.mul_le_mul_left (S+Q) alive
  simp only [Nat.mul_add] at mean hi lo ⊢
  omega

/-- Change from a bound a X ≤ a M + c B + err to a price.
The exact identity accounts for all signs of X-M and all rejections. -/
theorem dual {S Q X B Y F R J T a c Δ : Nat}
    (data : Ledger S Q X B Y F R J T) (pos : 0 < S+Q)
    (slope : S*c = (S+Q)*a+Δ) :
    (2*Δ+Q*c)*Y + Q*c*B + Δ*J = Δ*T + Q*a*X + Q*c*R := by
  obtain ⟨live, dead, cost⟩ := data
  have hi := congrArg (fun u => Q*c*u) live
  have lo := congrArg (fun u => Δ*u) dead
  have edge := congrArg (fun u => Q*X*u) slope
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [cost]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm,
    Nat.mul_comm] at hi lo edge ⊢
  omega

/-- All support lines use one ledger conversion. -/
theorem support {S Q X B Y F R J T M a c Δ err : Nat}
    (data : Ledger S Q X B Y F R J T) (pos : 0 < S+Q)
    (slope : S*c = (S+Q)*a+Δ) (bound : a*X ≤ a*M+c*B+err) :
    (2*Δ+Q*c)*Y + Δ*J ≤ Δ*T + Q*(a*M+c*R+err) := by
  have eq := dual data pos slope
  have hi := Nat.mul_le_mul_left Q bound
  simp only [Nat.mul_add, Nat.mul_assoc] at eq hi ⊢
  omega

/-- Cross-multiplied price under a delivery floor G. For positive G,Y,Δ
divide by Δ Y G to lower-bound attempts per actual delivery. -/
theorem floor {G Y Δ Q c T J budget : Nat}
    (bound : (2*Δ+Q*c)*Y + Δ*J ≤ Δ*T + Q*budget) (meets : G ≤ Y) :
    (2*Δ+Q*c)*Y*G ≤ Δ*T*G + Q*budget*Y := by
  have lo := Nat.mul_le_mul_right G bound
  have hi := Nat.mul_le_mul_left (Q*budget) meets
  simp only [Nat.add_mul] at lo ⊢
  omega

/-- S>0 and h≤s imply the strict positivity of the short-line
denominator. The same expression controls the final long line. -/
theorem denominator {S Q U V : Nat}
    (live : 0 < S) (allLive : 0 < U) (rare : (S+Q)*U ≤ S*V) :
    Q*U < S*V := by
  have h := Nat.mul_pos live allLive
  rw [Nat.add_mul] at rare
  omega

/-- On any long-epoch line with c/Z ≥ h/s, multiplication by U
bounds its price denominator below by V c (S V - Q U). -/
theorem longDenominator {S Q U V k K c Z : Nat}
    (positive : Q*U < S*V) (coeff : 0 < c)
    (large : k*U = V+K) (size : (S+Q)*U*Z ≤ S*V*c) :
    (S+Q)*(V*c+K*Z) < S*(V*(k+1)*c) := by
  have v : 0 < V := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) positive)
  have lo := Nat.mul_lt_mul_of_pos_right positive (Nat.mul_pos v coeff)
  have hi := Nat.mul_le_mul_left K size
  have scale := congrArg (fun u => S*V*c*u) large
  apply Nat.lt_of_mul_lt_mul_left (a := U)
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm,
    Nat.mul_comm, Nat.one_mul, Nat.mul_one] at lo hi scale ⊢
  omega

/-- Price under a floor through and including the threshold. -/
theorem shortFloor {k S Q U V X M L A B W D δ e Y F R J T G Δ : Nat}
    (count : Counts k U V X M L A B W D δ e)
    (data : Ledger S Q X B Y F R J T) (pos : 0 < S+Q)
    (small : k*U ≤ V) (slope : S*V = Q*U+Δ) (meets : G ≤ Y) :
    (2*Δ+Q*(U+V))*Y*G ≤ Δ*T*G + Q*(U*M+(U+V)*R+(V*D+U*δ))*Y := by
  have eq : S*(U+V) = (S+Q)*U+Δ := by
    rw [Nat.mul_add, Nat.add_mul, slope, Nat.add_assoc]
  have bound := Nat.le_trans (Nat.le_add_right _ _) (short count small)
  exact floor (support data pos eq bound) meets

/-- Price for any admissible excess-mark inequality above threshold. -/
theorem longFloor {k S Q U V X M L A B W D δ e Y F R J T G Δ K t Z a c d err : Nat}
    (count : Counts k U V X M L A B W D δ e)
    (data : Ledger S Q X B Y F R J T) (pos : 0 < S+Q) (allLive : 0 < U)
    (large : k*U = V+K) (scale : V*A = U*t)
    (marks : Z*X ≤ Z*M + a + c*t + d*e + err) (pay : K*d ≤ V*c)
    (slope : S*(V*(k+1)*c) = (S+Q)*(V*c+K*Z)+Δ) (meets : G ≤ Y) :
    (2*Δ+Q*(V*(k+1)*c))*Y*G ≤ Δ*T*G +
      Q*((V*c+K*Z)*M + (V*(k+1)*c)*R + (K*(a+err)+c*(V*(k*D+δ))))*Y := by
  have bound := line (long count allLive large scale) marks pay
  exact floor (support data pos slope bound) meets

/-- With two sources and three fair labels, a 5/4 floor has limiting
price at least 107/35 through nine slots, with finite corrections. -/
theorem fairFloor {k X H L A B W D δ e Y F R J T : Nat}
    (count : Counts k 1 8 X (2*H) L A B W D δ e)
    (data : Ledger 1 1 X B Y F R J T) (small : k ≤ 8) (meets : 5*H ≤ 4*Y) :
    107*Y + 35*J ≤ 35*T + 5*(9*R + 8*D + δ) := by
  have bound := Nat.le_trans (Nat.le_add_right _ _) (short count (by omega))
  have price := support (Δ := 7) data (by decide) (by decide) bound
  omega

/-- Exact slack on a limiting face. Suppose every mark count is m or
m+1, the opener bound is tight and the only excess omissions are the
first-slot waits, of mass w. No rejections or boundary corrections.
Multiply the difference "short chord minus actual cost" by Δ. -/
theorem slack {k S Q U V X B Y F T Δ M L A t w : Nat}
    (data : Ledger S Q X B Y F 0 0 T) (pos : 0 < S+Q)
    (slope : S*(U+V) = (S+Q)*U+Δ)
    (full : X = M+L) (scale : V*A = U*t)
    (exactCharge : (k+1)*B+t = k*A+L) (wait : B = A+w) :
    (2*Δ+Q*(U+V))*Y + Q*V*w = Δ*T + Q*U*M + Q*(k*U)*w := by
  have eq := dual data pos slope
  have gap : U*X + V*w = U*M + (U+V)*B + (k*U)*w := by
    rw [wait] at exactCharge
    have prod := congrArg (fun u => U*u) exactCharge
    rw [full, wait]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm, Nat.one_mul, Nat.mul_one] at prod scale ⊢
    omega
  have saved := congrArg (fun u => Q*u) gap
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_zero] at eq saved ⊢
  omega

/-- For positive waits, strict improvement is equivalent to crossing
the epoch threshold. Equality at the threshold follows from slack. -/
theorem threshold {k S Q U V X B Y F T Δ M L A t w : Nat}
    (data : Ledger S Q X B Y F 0 0 T) (dead : 0 < Q)
    (slope : S*(U+V) = (S+Q)*U+Δ)
    (full : X = M+L) (scale : V*A = U*t)
    (exactCharge : (k+1)*B+t = k*A+L) (wait : B = A+w) (gain : 0 < w) :
    Δ*T + Q*U*M < (2*Δ+Q*(U+V))*Y ↔ V < k*U := by
  have eq := slack data (by omega) slope full scale exactCharge wait
  have sign : Q*V*w < Q*(k*U)*w ↔ V < k*U := by
    rw [Nat.mul_lt_mul_right gain, Nat.mul_lt_mul_left dead]
  omega

/-- In units of 1/32 slot for the fair waiting example, the short
chord evaluated at 43/32 exceeds 132/32 by 1/(7·32) attempts. -/
theorem fairTen : (2*7+1*(1+8))*43 = 7*132 + 1*1*64 + 1 := by
  have ledgerTen : Ledger 1 1 92 3 43 46 0 0 132 := ⟨by decide, by decide, by decide⟩
  have exactSlack := slack (k := 9) (U := 1) (V := 8) (Δ := 7) (M := 64)
    (L := 28) (A := 2) (t := 16) (w := 1) ledgerTen (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  exact Nat.add_right_cancel (m := 8) exactSlack

end Routing.SpareCount
