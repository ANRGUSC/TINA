import Sea.Decision

/-!
# Occupancy and attempt costs for held matchings

Analyze one right vertex at a time. Matching permits at most one offer
to it per slot. A matched vertex receives an offer every slot except
possibly the first, and an unmatched one still serves its resident.
The law of other exits need not factor. All expectations are scaled to
integer counts, with a common denominator across times and lanes.
-/

namespace Routing.MatchFlow

open Decision

structure Counts where
  full : Bool
  admitted : Nat := 0
  rejected : Nat := 0
  failed : Nat := 0
  attempts : Nat := 0

def tick (s : Counts) (offer live : Bool) : Counts :=
  let busy := s.full || offer
  let left := busy && !live
  { full := left
    admitted := s.admitted + (!s.full && offer).toNat
    rejected := s.rejected + (s.full && offer).toNat
    failed := s.failed + left.toNat
    attempts := s.attempts + offer.toNat + busy.toNat }

/-- A block has n+2 slots and at most one setup loss. -/
def hold (q active setup live : Bool) : Nat → Counts
  | 0 => tick (tick ⟨q,0,0,0,0⟩ (active && !setup) live) active live
  | n+1 => tick (hold q active setup live n) active live

def fresh (q active : Bool) := (!q && active).toNat
def hit (q live : Bool) := (q && live).toNat
def miss (q active live : Bool) := (!q && active && !live).toNat
def lost (active setup : Bool) := (active && setup).toNat

theorem boundary (q active setup live : Bool) (n : Nat) :
    (hold q active setup live n).full = ((q || active) && !live) := by
  induction n with
  | zero => cases q <;> cases active <;> cases setup <;> cases live <;> rfl
  | succ n ih =>
    rw [hold]
    simp only [tick, ih]
    cases q <;> cases active <;> cases live <;> rfl

/-- The entering resident is credited once. The final resident still
requires one exit attempt. These two credits cancel at internal boundaries. -/
theorem packet (q active setup live : Bool) (n : Nat) :
    let z := hold q active setup live n
    let b := n+2
    z.attempts + z.full.toNat =
      2*z.admitted + z.rejected + z.failed + q.toNat ∧
    z.admitted ≤ b * fresh q active + b * hit q live ∧
    b * q.toNat ≤ z.failed + b * hit q live ∧
    b * fresh q active ≤ z.admitted + b * miss q active live + lost active setup ∧
    z.failed ≤ b * q.toNat + b * miss q active live ∧
    z.rejected ≤ b * ((q && active).toNat + miss q active live) := by
  induction n with
  | zero => cases q <;> cases active <;> cases setup <;> cases live <;> decide
  | succ n ih =>
    have h := boundary q active setup live n
    dsimp only at *
    rw [hold]
    simp only [tick, h]
    rw [h] at ih
    cases q <;> cases active <;> cases live <;>
      simp [fresh, hit, miss, lost, Nat.mul_add] at ih ⊢ <;> omega

/-- The fractions for copy and live on redraw are C/(C+R) and L/(L+H).
The old occupancy is compatible with the old mask. -/
def post (C R L H : Nat) (q active setup old : Bool) (n : Nat) :=
  C*(L+H) * (hold q active setup old n).full.toNat +
  R * (L * (hold q active setup true n).full.toNat +
       H * (hold q active setup false n).full.toNat)

theorem marginal (C R L H : Nat) (q active setup old : Bool) (n : Nat)
    (compatible : q = true → old = false) :
    post C R L H q active setup old n + (R*L)*q.toNat =
      ((C+R)*(L+H))*q.toNat + (R*H)*fresh q active +
      C*(L+H)*miss q active old := by
  unfold post
  simp only [boundary]
  cases q <;> cases active <;> cases old <;>
    simp [fresh, miss, Nat.add_mul, Nat.mul_add] at compatible ⊢ <;> omega

variable {W : Type}

/-- Average the conditional identity over any weighted pre-mask histories.
The commands and the old mask may be correlated through the entire past. -/
theorem history (P : Law W) (C R L H n : Nat) (q active setup old : W → Bool)
    (ok : ∀ w, P.live w → q w = true → old w = false) :
    P.total (fun w => post C R L H (q w) (active w) (setup w) (old w) n) +
      (R*L)*P.total (fun w => (q w).toNat) =
    ((C+R)*(L+H))*P.total (fun w => (q w).toNat) +
      (R*H)*P.total (fun w => fresh (q w) (active w)) +
      C*(L+H)*P.total (fun w => miss (q w) (active w) (old w)) := by
  have h := P.total_congr (fun w hw =>
    marginal C R L H (q w) (active w) (setup w) (old w) n (ok w hw))
  simp only [Law.total_add, ← Law.scale] at h
  exact h

def accum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => accum f t + f t

/-- D is the denominator, U and V the live and dead redraw weights.
B is the weighted contribution from new failures under a copy. -/
abbrev Balance (D U V start finish K A B : Nat) :=
  D*finish + U*K = D*start + V*A + B

theorem telescope (D U V : Nat) (K A B : Nat → Nat) (n : Nat)
    (step : ∀ t, t < n → Balance D U V (K t) (K (t+1)) (K t) (A t) (B t)) :
    Balance D U V (K 0) (K n) (accum K n) (accum A n) (accum B n) := by
  induction n with
  | zero => simp [Balance, accum]
  | succ n ih =>
    have prev := ih (fun t ht => step t (by omega))
    have now := step n (by omega)
    simp only [Balance, accum, Nat.mul_add] at prev now ⊢
    omega

/-- Combine any integer-weighted family of lanes with a common marginal. -/
theorem aggregate (P : Law W) (D U V : Nat) (start finish K A B : W → Nat)
    (h : ∀ w, P.live w → Balance D U V (start w) (finish w) (K w) (A w) (B w)) :
    Balance D U V (P.total start) (P.total finish) (P.total K) (P.total A) (P.total B) := by
  have z := P.total_congr (fun w hw => h w hw)
  simp only [Law.total_add, ← Law.scale] at z
  exact z

/-- A lower comparison can forget both the entering backlog and copy misses. -/
theorem lower {D U V start finish K A B b Y F J T eY eF : Nat}
    (flow : Balance D U V start finish K A B)
    (deliver : Y ≤ b*A + eY) (fail : b*K ≤ F + eF)
    (ledger : T = 2*Y + J + F) :
    (2*U+V)*Y + b*(D*start+B) + U*J ≤
      U*T + b*D*finish + V*eY + U*eF := by
  have h := congrArg (fun z => b*z) flow
  have y := Nat.mul_le_mul_left V deliver
  have f := Nat.mul_le_mul_left U fail
  rw [ledger]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    at h y f ⊢
  omega

/-- Tracking supplies the other two errors and a cap on rejected first hops. -/
theorem upper {D U V start finish K A B b Y F J T eA eK cap : Nat}
    (flow : Balance D U V start finish K A B)
    (deliver : b*A ≤ Y + eA) (fail : F ≤ b*K + eK)
    (reject : J ≤ cap) (ledger : T = 2*Y + J + F) :
    U*T + b*D*finish ≤
      (2*U+V)*Y + b*(D*start+B) + U*cap + V*eA + U*eK := by
  have h := congrArg (fun z => b*z) flow
  have y := Nat.mul_le_mul_left V deliver
  have f := Nat.mul_le_mul_left U fail
  have j := Nat.mul_le_mul_left U reject
  rw [ledger]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    at h y f j ⊢
  omega

/-- Weight all lane, time and traffic triples together. Attempts here count
only actual slots. Add the terminal residents for the final drain. -/
theorem packet_totals (P : Law W) (q active setup live : W → Bool) (n : Nat) :
    let b := n+2
    let z := fun w => hold (q w) (active w) (setup w) (live w) n
    let K := P.total fun w => (q w).toNat
    let A := P.total fun w => fresh (q w) (active w)
    let N := P.total fun w => hit (q w) (live w)
    let X := P.total fun w => miss (q w) (active w) (live w)
    let M := P.total fun w => (q w && active w).toNat
    let S := P.total fun w => lost (active w) (setup w)
    let Y := P.total fun w => (z w).admitted
    let J := P.total fun w => (z w).rejected
    let F := P.total fun w => (z w).failed
    P.total (fun w => (z w).attempts) + P.total (fun w => (z w).full.toNat) =
      2*Y + J + F + K ∧
    Y ≤ b*A + b*N ∧ b*K ≤ F + b*N ∧ b*A ≤ Y + b*X + S ∧
    F ≤ b*K + b*X ∧ J ≤ b*(M+X) := by
  have h (w : W) := packet (q w) (active w) (setup w) (live w) n
  have l := P.total_congr (fun w _ => (h w).1)
  have a := P.total_le (fun w _ => (h w).2.1)
  have f := P.total_le (fun w _ => (h w).2.2.1)
  have d := P.total_le (fun w _ => (h w).2.2.2.1)
  have e := P.total_le (fun w _ => (h w).2.2.2.2.1)
  have j := P.total_le (fun w _ => (h w).2.2.2.2.2)
  simp only [Law.total_add, ← Law.scale] at l a f d e j
  exact ⟨l,a,f,d,e,j⟩

/-- A release of an entering resident requires a redraw. A new failed
admission either follows a redraw or was already aimed at a blocked lane. -/
theorem flags (q active old live redraw : Bool)
    (ok : q = true → old = false) (copy : redraw = false → live = old) :
    hit q live ≤ redraw.toNat ∧
    miss q active live ≤ redraw.toNat + miss q active old := by
  cases q <;> cases active <;> cases old <;> cases live <;> cases redraw <;>
    simp [hit, miss] at *

/-- Finite bounds with a release budget N, failed activations X, lost
setups S and a rejection budget cap. Initial occupancy may be nonzero. -/
theorem prices {D U V start finish K A B b Y F J T N X S cap : Nat}
    (flow : Balance D U V start finish K A B)
    (deliver : Y ≤ b*A + b*N) (fail : b*K ≤ F + b*N)
    (track : b*A ≤ Y + b*X + S) (retry : F ≤ b*K + b*X)
    (reject : J ≤ cap) (ledger : T = 2*Y + J + F) :
    (2*U+V)*Y ≤ U*T + b*D*finish + (U+V)*b*N ∧
    U*T ≤ (2*U+V)*Y + b*(D*start+B) + (U+V)*b*X + V*S + U*cap := by
  have lo := lower flow deliver fail ledger
  have h : b*A ≤ Y + (b*X + S) := by omega
  have hi := upper flow h retry reject ledger
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    at lo hi ⊢
  omega

/-- Different live marginals can be compared in one common unit u.
The lane price is 2 + v(w)/u after rescaling its two inequalities. -/
theorem lane_prices (P : Law W) (u : Nat) (v Y T low high : W → Nat)
    (h : ∀ w, P.live w →
      (2*u+v w)*Y w ≤ u*T w + low w ∧ u*T w ≤ (2*u+v w)*Y w + high w) :
    2*u*P.total Y + P.total (fun w => v w*Y w) ≤ u*P.total T + P.total low ∧
    u*P.total T ≤ 2*u*P.total Y + P.total (fun w => v w*Y w) + P.total high := by
  have a := P.total_le (fun w hw => (h w hw).1)
  have b := P.total_le (fun w hw => (h w hw).2)
  simp only [Nat.add_mul, Law.total_add, ← Law.scale] at a b
  exact ⟨a,b⟩

/-- On a live match the first offer is lost only once even when setup
and an entering resident coincide. A new blocked match saves one packet. -/
theorem matched (q active setup live : Bool) (n : Nat) :
    (hold q active setup live n).admitted + (active && live && (q || setup)).toNat =
      (n+2)*(active && live).toNat + miss q active live := by
  induction n with
  | zero => cases q <;> cases active <;> cases setup <;> cases live <;> decide
  | succ n ih =>
    rw [hold]
    simp only [tick, boundary]
    cases q <;> cases active <;> cases live <;>
      simp [miss] at ih ⊢ <;> omega

theorem matched_total (P : Law W) (q active setup live : W → Bool) (n : Nat) :
    P.total (fun w => (hold (q w) (active w) (setup w) (live w) n).admitted) +
      P.total (fun w => (active w && live w && (q w || setup w)).toNat) =
    (n+2)*P.total (fun w => (active w && live w).toNat) +
      P.total (fun w => miss (q w) (active w) (live w)) := by
  have h := P.total_congr (fun w _ => matched (q w) (active w) (setup w) (live w) n)
  simp only [Law.total_add, ← Law.scale] at h
  exact h

theorem drain {slots K next finish Y J F : Nat}
    (ledger : slots + next = 2*Y + J + F + K)
    (carried : next = K + finish) : slots + finish = 2*Y + J + F := by
  omega

theorem rescale {U V Y T lo hi : Nat} (k : Nat)
    (h : (2*U+V)*Y ≤ U*T + lo ∧ U*T ≤ (2*U+V)*Y + hi) :
    (2*(k*U)+k*V)*Y ≤ k*U*T + k*lo ∧ k*U*T ≤ (2*(k*U)+k*V)*Y + k*hi := by
  have a := Nat.mul_le_mul_left k h.1
  have b := Nat.mul_le_mul_left k h.2
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    at a b ⊢
  exact ⟨a,b⟩

end Routing.MatchFlow
