import Sea.SpareAge

/-!
# Biased reports, the capped surcharge and reserved matching rank

The dead stay and revival weights are U,H. Live to dead has weight L
and the copy weight P satisfies P+L=U. The dead-potential recurrence
only uses U,H, so its table is shared with the fair calculation.
-/
namespace Routing.SparePlateau

/-- Check the increment recurrence before the cap. A and B are
successive dead increments and C is the second live increment.
X and W scale s q r u^i and s q r u^i p^(d-i-2), respectively. -/
theorem increments {U H L P X W A B C : Nat}
    (pos : 0 < U) (copy : P+L = U)
    (first : (U+H)*A + P*W = (U+H)*X)
    (second : (U+H)*B + U*W = U*X)
    (live : (U+H)*H*C = U*H*X+U*L*W) :
    U*A = U*B+H*C := by
  have a := congrArg (fun n => U*n) first
  have b := congrArg (fun n => U*n) second
  have c := congrArg (fun n => U*W*n) copy
  apply Nat.eq_of_mul_eq_mul_left (show 0 < U+H by omega)
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] at a b c live ⊢
  omega

open SpareAge

variable {U H d : Nat} (t : Table U H d)

/-- Sharpen the dead potential bound by the dead stay probability. -/
theorem strongDiff (i : Nat) :
    (U+H)*t.wait (i+1) + U*t.dead i ≤ (U+H)*t.wait i + U*t.dead (i+1) := by
  have old := Nat.mul_le_mul_left U (t.diff (i+1))
  have now := t.balance i
  have later := t.balance (i+1)
  have seq := t.budget i
  rw [show i+2 = i+1+1 from rfl] at seq
  have up := Nat.mul_le_mul_left U (t.costly i)
  have up' := Nat.mul_le_mul_left U (t.costly (i+1))
  have paid := Nat.mul_le_mul_left H (t.rising (i+1))
  simp only [Nat.mul_add, Nat.mul_sub_left_distrib] at old seq
  omega

theorem strongProbe (i : Nat) :
    (U+H)*t.wait i ≤ (U+H)*t.wait 0 + U*t.dead i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have a := strongDiff t i
    omega

/-- L/(U+H) is the chance of a live report turning dead.
J/(U+H) is its complement. Dead rows retain their old weights. -/
def before (L : Nat) (x used : Bool) (i : Nat) :=
  (U+H)*t.value x i + (if used && x then L*t.wait 0 else 0)

def after (J L : Nat) (x used : Bool) (i : Nat) :=
  (U+H)*t.charge x used i +
    (if x then J else U)*t.value x (Table.nextGap used i) +
    (if x then L else H)*t.value (!x) (Table.nextGap used i) +
    (if used && !x then H*t.wait 0 else 0)

theorem step {J L : Nat} (mass : J+L = U+H) (x used : Bool) (i : Nat) :
    before t L x used i ≤ after t J L x used i := by
  cases x with
  | false =>
    cases used with
    | false => exact t.step false false i
    | true => exact t.step false true i
  | true =>
    cases used <;>
      simp only [before, after, Table.charge, Table.value, Table.nextGap,
        Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, if_false,
        if_true, t.fresh, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    · rw [← mass, Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left J (t.rising i))
        (Nat.mul_le_mul_left L (Nat.le_trans (t.rising i) (t.wait_ge (i+1))))
    · exact Nat.le_refl _

theorem tight {J L : Nat} (mass : J+L = U+H) (x used : Bool) (i : Nat)
    (safe : used = true → x = true) (reserve : x = true → i < d → used = true) :
    before t L x used i = after t J L x used i := by
  cases x with
  | false => cases used <;> exact t.tight false _ i safe reserve
  | true =>
    cases used <;>
      simp only [before, after, Table.charge, Table.value, Table.nextGap,
        Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, if_false,
        if_true, t.fresh, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    · have cap : d ≤ i := Nat.le_of_not_gt (fun h => by cases reserve rfl h)
      have hi := t.flat i cap
      have hj := t.flat (i+1) (by omega)
      rw [← mass, Nat.add_mul, ← hj.1, hi.2, hi.1]

/-- Accumulate the expected conditional inequalities. R and F are
the live-use and dead-use prices. charge is the total selected charge
including its probability denominator. -/
def total (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total x n + x n

theorem telescope {R F n : Nat} {live dead charge value : Nat → Nat}
    (localBound : ∀ i, i < n → value i + R*live i ≤
      charge i + value (i+1) + F*dead i) :
    value 0 + R*total live n ≤ total charge n + value n + F*total dead n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have old := ih (fun i hi => localBound i (by omega))
    have inc := localBound n (by omega)
    simp only [total, Nat.mul_add]
    omega

/-- S and Q are the live and dead weights. B/N and G/N are the
two success posteriors β and γ, Z/N = z. A surcharge C/N ≤ z has
live coefficient Q(G+C)/(SN) and dead coefficient (N-G-C)/N. -/
theorem determinant {S Q B G Z N C : Nat}
    (gap : B = G+Z) (posterior : S*B+Q*G = S*N)
    (cap : C ≤ Z) (bounded : B ≤ N) :
    B*(S*(N-(G+C))) = G*(Q*(G+C)) + S*N*(Z-C) := by
  have rem := Nat.sub_add_cancel (show G+C ≤ N by omega)
  have z := Nat.sub_add_cancel cap
  have a := congrArg (fun n => B*S*n) rem
  have b := congrArg (fun n => n*(G+C)) posterior
  have c := congrArg (fun n => S*N*n) z
  have e := congrArg (fun n => S*N*n) gap
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] at a b c e ⊢
  omega

/-- Scale a signed lower bound down to any smaller coefficient.
A nonnegative charge also covers a negative difference. -/
theorem scale {C V X Y T : Nat} (cap : C ≤ V) (price : V*X ≤ T + V*Y) :
    C*X ≤ T + C*Y := by
  by_cases small : X ≤ Y
  · have h := Nat.mul_le_mul_left C small
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show Y ≤ X by omega)
  rw [hu, Nat.mul_add] at price ⊢
  have h := Nat.mul_le_mul_right u cap
  omega

/-- Combine the nonnegative occupancy charge F and the rejection
cost. A bound priced at X/N = pV can be capped at C/N ≤ z without
assuming that Q times live uses exceed S times dead uses. -/
theorem combine {S Q B G Z N C X E F L D : Nat}
    (gap : B = G+Z) (posterior : S*B+Q*G = S*N)
    (bounded : B ≤ N) (clip : C = min X Z)
    (charge : X*(Q*L) ≤ F+X*(S*D))
    (base : S*((N-B)*L+(N-G)*D)+F ≤ S*N*E) :
    Q*(G+C)*L + S*(N-(G+C))*D ≤ S*N*E := by
  have paid := scale (show C ≤ X by omega) charge
  have live : S*(N-B) = Q*G := by
    have h := congrArg (fun n => S*n) (Nat.sub_add_cancel bounded)
    simp only [Nat.mul_add] at h
    omega
  have residual : N-G = (N-(G+C))+C := by omega
  rw [residual, Nat.mul_add S, ← Nat.mul_assoc S (N-B), live] at base
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] at base paid ⊢
  omega

/-- E is the excess over (2+q/s)Y, including any endpoint allowance.
The coefficient comparison works at every report mix. -/
theorem premium {S Q B G Z N C X Y E L D : Nat}
    (pos : 0 < N) (gap : B = G+Z) (posterior : S*B+Q*G = S*N)
    (bounded : B ≤ N) (clip : C = min X Z)
    (deliver : N*Y = B*L+G*D)
    (cost : Q*(G+C)*L + S*(N-(G+C))*D ≤ S*N*E) :
    Q*(G+C)*Y ≤ S*B*E := by
  have coef := determinant gap posterior (show C ≤ Z by omega) bounded
  have h := congrArg (fun n => n*D) coef
  have y := congrArg (fun n => Q*(G+C)*n) deliver
  have t := Nat.mul_le_mul_left B cost
  apply Nat.le_of_mul_le_mul_left _ pos
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] at h y t ⊢
  omega

/-- When X/N = pV reaches z both report types have the same lower
premium. The expression is then q/s per delivery. -/
theorem plateau {S Q B G Z N X Y E L D : Nat}
    (pos : 0 < N) (live : 0 < B)
    (gap : B = G+Z) (posterior : S*B+Q*G = S*N)
    (bounded : B ≤ N) (old : Z ≤ X)
    (deliver : N*Y = B*L+G*D)
    (cost : Q*(G+min X Z)*L + S*(N-(G+min X Z))*D ≤ S*N*E) :
    Q*Y ≤ S*E := by
  have bound := premium pos gap posterior bounded rfl deliver cost
  rw [Nat.min_eq_right old, ← gap] at bound
  apply Nat.le_of_mul_le_mul_left _ live
  simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using bound

/-- A fixed full matching has sM successes, qM failures and qM
rejections in the limiting ledger. Its price is 2/s. -/
theorem fixed {S Q Y F J T M : Nat}
    (live : 0 < S) (success : (S+Q)*Y = S*M)
    (failure : (S+Q)*F = Q*M) (reject : M = Y+J)
    (cost : T = 2*Y+F+J) : S*T = 2*(S+Q)*Y := by
  have a := congrArg (fun n => Q*n) success
  have b := congrArg (fun n => S*n) failure
  have f : S*F = Q*Y := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < S+Q by omega)
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at a b ⊢
    omega
  rw [reject] at success
  rw [cost]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm, Nat.mul_two, Nat.two_mul] at success f ⊢
  omega

/-- R i is the total reservations due to uses at most i dates ago.
X is the total uses. The geometric term power i is M times u^i.
Truncation at the end of the horizon can only reduce the charge. -/
theorem reservations {S Q U H L d X M : Nat} {power R : Nat → Nat}
    (pos : 0 < U+H) (odds : S*L = Q*H)
    (start : power 0 = M) (zero : R 0 = 0)
    (survive : ∀ i, i < d → (U+H)*power (i+1) = U*power i)
    (sum : ∀ i, i < d → (U+H)*R (i+1) ≤ L*X + U*R i) :
    S*M*R d + Q*power d*X ≤ Q*M*X := by
  induction d with
  | zero => simp [zero, start]
  | succ n ih =>
    have old := ih (fun i hi => survive i (by omega)) (fun i hi => sum i (by omega))
    have a := Nat.mul_le_mul_left U old
    have f := Nat.mul_le_mul_left (S*M) (sum n (by omega))
    have g := congrArg (fun t => Q*X*t) (survive n (by omega))
    have l := congrArg (fun t => M*X*t) odds
    apply Nat.le_of_mul_le_mul_left _ pos
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] at a f g l ⊢
    omega

/-- Rank guarantee after charging reservations. W is M times
1-u^d and err accommodates the service boundary term. -/
theorem rank {S Q M R X P W B N Y err : Nat}
    (loss : P ≤ X+R) (held : S*M*R ≤ Q*W*X)
    (service : B*X ≤ N*Y + err) :
    S*M*B*P ≤ (S*M+Q*W)*(N*Y+err) := by
  have use := Nat.mul_le_mul_left (S*M) loss
  rw [Nat.mul_add] at use
  have net : S*M*P ≤ (S*M+Q*W)*X := by
    rw [Nat.add_mul]
    omega
  have lo := Nat.mul_le_mul_left B net
  have hi := Nat.mul_le_mul_left (S*M+Q*W) service
  apply Nat.le_trans _ hi
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using lo

end Routing.SparePlateau
