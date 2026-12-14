import Std

/-!
# Accounting for omitted tests on matching graphs

Clear denominators of expectations once. L and D are the live and blocked
weights, P and Q the copy and redraw weights. Nonnegative integers avoid
rounding or truncated subtraction even when the premium is negative.
-/

namespace Routing.MatchTests

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

private theorem append (f : Nat → Nat) (n : Nat) :
    total f (n+1) = total f n + f n := rfl

/-- Sum an arbitrary family of local conditional moment identities. -/
theorem sum_eq {u v n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → u*f i = v*g i) :
    u*total f n = v*total g n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have s := ih fun i hi => h i (by omega)
    simp only [total, Nat.mul_add, s, h n (by omega)]

/-- The untested labels split into previously marked live (B) and
unmarked (U). K counts live tested labels and Z the unmarked live omissions.
Only the overall live mean and the unmarked conditional mean are needed. -/
theorem tested {L D H A B U K Z : Nat}
    (split : H = A + B + U)
    (marginal : (L+D)*(K+B+Z) = L*H)
    (unseen : (L+D)*Z = L*U) :
    (L+D)*K + D*B = L*A := by
  rw [split] at marginal
  simp only [Nat.mul_add, Nat.add_mul] at marginal unseen ⊢
  omega

/-- Equation (2), with R counted in both the recovery and the deliveries. -/
theorem identity {L D A B K F R J Y T : Nat}
    (mean : (L+D)*K + D*B = L*A)
    (attempts : A = K+F) (recover : Y = K+R) (ledger : T = 2*Y+J+F) :
    L*T + D*R = (2*L+D)*Y + L*J + D*B := by
  rw [attempts] at mean
  rw [ledger, recover]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] at mean ⊢
  omega

/-- Combine the conditional moments from any finite number of observation
classes without assuming the observed test sets are deterministic. -/
theorem omission_cost {L D H A B K F R J Y T n : Nat} {unmarked live : Nat → Nat}
    (split : H = A + B + total unmarked n)
    (marginal : (L+D)*(K+B+total live n) = L*H)
    (blind : ∀ i, i < n → (L+D)*live i = L*unmarked i)
    (attempts : A = K+F) (recover : Y = K+R) (ledger : T = 2*Y+J+F) :
    L*T + D*R = (2*L+D)*Y + L*J + D*B :=
  identity (tested split marginal (sum_eq blind)) attempts recover ledger

/-- There are n+1 epochs indexed from zero. z is the mean size of the
first test set carried forward from the most recent draw. -/
theorem telescope {P Q n : Nat} {a z : Nat → Nat}
    (start : z 0 = a 0)
    (step : ∀ i, i < n → (P+Q)*z (i+1) = P*z i + Q*a (i+1)) :
    Q*total a (n+1) + P*z 0 = Q*total z (n+1) + P*z n := by
  induction n with
  | zero => simp [total, start]
  | succ n ih =>
    have h := ih fun i hi => step i (by omega)
    have k := step n (by omega)
    rw [Nat.add_mul] at k
    rw [append a (n+1), append z (n+1), Nat.mul_add, Nat.mul_add]
    omega

/-- On copies, each label absent from the next first-slot test set
contributes an omission. The first epoch and the last set are unpaired. -/
theorem copies {P Q n : Nat} {a S B : Nat → Nat}
    (miss : ∀ i, i < n → P*S i ≤ P*a (i+1) + (P+Q)*B (i+1)) :
    P*total S n ≤ P*total a (n+1) + (P+Q)*total B (n+1) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h := ih fun i hi => miss i (by omega)
    have k := miss n (by omega)
    rw [append S n, append a (n+1), append B (n+1)]
    simp only [Nat.mul_add]
    omega

/-- Sum of later additions is at most B/p + d/r. Here B may include
all slots, and d has the same expectation scale as the other counts. -/
theorem additions {P Q n d extra : Nat} {a z S B : Nat → Nat}
    (start : z 0 = a 0)
    (step : ∀ i, i < n → (P+Q)*z (i+1) = P*z i + Q*a (i+1))
    (miss : ∀ i, i < n → P*S i ≤ P*a (i+1) + (P+Q)*B (i+1))
    (endZ : z n ≤ d) (endS : S n ≤ d)
    (count : total S (n+1) = total z (n+1) + extra) :
    (P*Q)*extra ≤ (P+Q)*Q*total B (n+1) + (P+Q)*P*d := by
  have x := congrArg (fun t => P*t) (telescope start step)
  have y := Nat.mul_le_mul_left Q (copies miss)
  have u := Nat.mul_le_mul_left (P*P) endZ
  have v := Nat.mul_le_mul_left (P*Q) endS
  rw [append S n] at count
  have w := congrArg (fun t => P*Q*t) count
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] at x y u v w ⊢
  omega

/-- For a stretch with t+1 epochs of k+1 slots, the all-live event
of weight u/v gives at least k omissions per excess label per epoch. -/
theorem stretch {k t u v delta B : Nat}
    (charge : u*(((k+1)*(t+1)-1)*delta) ≤ v*B) :
    (k*u)*((t+1)*delta) ≤ v*B := by
  have h : k*(t+1) ≤ (k+1)*(t+1)-1 := by
    rw [Nat.add_mul]
    omega
  have z := Nat.mul_le_mul_left u (Nat.mul_le_mul_right delta h)
  apply Nat.le_trans _ charge
  simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using z

theorem competition {u v n : Nat} {extra B : Nat → Nat}
    (charge : ∀ i, i < n → u*extra i ≤ v*B i) :
    u*total extra n ≤ v*total B n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have s := ih fun i hi => charge i (by omega)
    have h := charge n (by omega)
    simp only [total, Nat.mul_add]
    omega

/-- Equation (3) before dividing by the slot count. u/v = (b-1)s^d,
base = H times the matching support, and blocked covers admissions
to dead lanes. W counts deliveries in the chosen weight direction. -/
theorem vector {P Q b u v W base blocked extra deficit d B : Nat}
    (admissionsBound : W ≤ base + blocked + b*(extra+deficit))
    (later : P*Q*extra ≤ (P+Q)*Q*B + (P+Q)*P*d)
    (conflict : u*deficit ≤ v*B) :
    P*Q*u*W ≤ P*Q*u*(base+blocked) +
      b*((P+Q)*Q*u + P*Q*v)*B + b*(P+Q)*P*u*d := by
  have a := Nat.mul_le_mul_left (P*Q*u) admissionsBound
  have c := Nat.mul_le_mul_left (b*u) later
  have e := Nat.mul_le_mul_left (b*P*Q) conflict
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] at a c e ⊢
  omega

/-- If W exceeds the support and finite error budget by an additional
G in scaled units, the cost comparison has a premium of at least D*G.
N and K are respectively the common denominator and the coefficient
of B from vector. The finite budget includes the terminal correction. -/
theorem premium {N K W budget G L D T R Y J B : Nat}
    (bound : N*W ≤ budget + K*B)
    (gap : budget + K*R + G ≤ N*W)
    (cost : L*T + D*R = (2*L+D)*Y + L*J + D*B) :
    K*(2*L+D)*Y + D*G ≤ K*L*T := by
  have h : K*R + G ≤ K*B := by omega
  have u := Nat.mul_le_mul_left D h
  have v := congrArg (fun t => K*t) cost
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] at u v ⊢
  omega

/-- Strict excess above the terminal and finite-horizon allowance makes
the pooled cost strictly greater than the limiting minimum. -/
theorem strict {N K W budget L D T R Y J B : Nat}
    (dead : 0 < D) (bound : N*W ≤ budget + K*B)
    (gap : budget + K*R < N*W)
    (cost : L*T + D*R = (2*L+D)*Y + L*J + D*B) :
    (2*L+D)*Y < L*T := by
  have h := premium (G := 1) bound gap cost
  rw [Nat.mul_one, Nat.mul_assoc K (2*L+D), Nat.mul_assoc K L] at h
  apply Nat.lt_of_mul_lt_mul_left (a := K)
  omega

/-- For a matchable set every live subset can be covered. Summing its
marginals gives s*n, bounded by s*m and tight when n=m. -/
theorem aggregate {L D mass n m : Nat} {hits : Nat → Nat}
    (size : n ≤ m) (each : ∀ i, i < n → (L+D)*hits i = L*mass) :
    (L+D)*total hits n = L*mass*n ∧ (L+D)*total hits n ≤ L*mass*m := by
  have eq : (L+D)*total hits n = L*mass*n := by
    clear size
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [total, Nat.mul_add, ih (fun i hi => each i (by omega)),
          each n (by omega), Nat.mul_succ]
  exact ⟨eq, eq ▸ Nat.mul_le_mul_left (L*mass) size⟩

/-- Complete two-by-three graph with fair bits. Given relay labels
i,j,k, tally how many of eight masks allow a first and a second match. -/
def tally (i j k : Bool) (threshold : Nat) : Nat :=
  let bit := [false, true]
  (bit.map fun a => (bit.map fun b => (bit.map fun c =>
    decide (threshold ≤ (i && a).toNat + (j && b).toNat + (k && c).toNat)
      |>.toNat).sum).sum).sum

theorem complete :
    (∀ i j k : Bool, i.toNat + j.toNat + k.toNat ≤ 2 →
      tally i j k 1 ≤ 6 ∧ tally i j k 2 ≤ 2) ∧
    tally true true false 1 = 6 ∧ tally true true false 2 = 2 ∧
    tally true true true 1 = 7 ∧ tally true true true 2 = 4 := by decide

end Routing.MatchTests
