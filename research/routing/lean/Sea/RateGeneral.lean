import Sea.RareClock
import Sea.RareResidual

/-!
# Finite and geometric horizons for pooled cost

A signed projection of the two payment coordinates has an integer
representation on a common grid. We minimize, reversing the projection
for a support maximum. Input tables obey the finite and geometric
Bellman equations on that grid. Row nonexpansiveness gives both axes
and the distance recursion for RareClock.matched.
-/

namespace Routing.RateGeneral

open BellmanDrift RareResidual

variable {S : Type}

/-- Supremum distance on a finite list. -/
def dist (x y : S → Int) : List S → Int
  | [] => 0
  | s :: ss => max (max (x s - y s) (y s - x s)) (dist x y ss)

theorem dist_nonneg (x y : S → Int) (ss : List S) : 0 ≤ dist x y ss := by
  induction ss with
  | nil => exact Int.le_refl _
  | cons s ss ih => exact Int.le_trans ih (Int.le_max_right ..)

private theorem cover (x y : S → Int) (s : S) (ss : List S) (hs : s ∈ ss) :
    x s ≤ y s + dist x y ss ∧ y s ≤ x s + dist x y ss := by
  induction ss with
  | nil => contradiction
  | cons t ts ih =>
    rw [dist]
    rcases List.mem_cons.mp hs with h|h
    · subst t
      omega
    · have := ih h
      omega

theorem dist_covers (x y : S → Int) (ss : List S) (full : ∀ s, s ∈ ss) :
    Within (dist x y ss) x y :=
  fun s => cover x y s ss (full s)

/-- Bound a distance after multiplying through by a common denominator. -/
theorem dist_bound (x y : S → Int) (ss : List S) {m b : Int}
    (hb : 0 ≤ b)
    (h : ∀ s, m*x s ≤ m*y s + b ∧ m*y s ≤ m*x s + b) :
    m * dist x y ss ≤ b := by
  induction ss with
  | nil => simpa [dist]
  | cons s ss ih =>
    rw [dist]
    by_cases h1 : max (x s - y s) (y s - x s) ≤ dist x y ss
    · rwa [Int.max_eq_right h1]
    rw [Int.max_eq_left (by omega)]
    have := h s
    by_cases h2 : x s - y s ≤ y s - x s
    · rw [Int.max_eq_right h2, Int.mul_sub]
      omega
    · rw [Int.max_eq_left (by omega), Int.mul_sub]
      omega

private theorem clockStep (x y z a : S → Int) (ss : List S)
    {m e k d b : Int} (hm : 0 < m) (he : 0 ≤ e) (hk : 0 ≤ k)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hy : Within d x y)
    (ha : Within (m*b) (fun s => m*x s) a)
    (eq : ∀ s, m*((k+e)*z s) = m*(k*y s) + e*a s) :
    (k+e)*dist x z ss ≤ k*d + e*b := by
  apply dist_bound x z ss
    (Int.add_nonneg (Int.mul_nonneg hk hd) (Int.mul_nonneg he hb))
  intro s
  have aux := eq s
  have lo := Int.add_le_add (Int.mul_le_mul_of_nonneg_left (hy s).1
    (Int.mul_nonneg (Int.le_of_lt hm) hk)) (Int.mul_le_mul_of_nonneg_left (ha s).1 he)
  have hi := Int.add_le_add (Int.mul_le_mul_of_nonneg_left (hy s).2
    (Int.mul_nonneg (Int.le_of_lt hm) hk)) (Int.mul_le_mul_of_nonneg_left (ha s).2 he)
  constructor <;> apply Int.le_of_mul_le_mul_left _ hm <;>
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm,
      Int.mul_comm] at aux lo hi ⊢ <;> omega

private theorem normalStep (x y : S → Int) (ss : List S)
    {m b : Int} (hm : 0 < m) (hb : 0 ≤ b)
    (ha : Within (m*b) (fun s => m*x s) (fun s => m*y s)) :
    dist x y ss ≤ b := by
  apply Int.le_of_mul_le_mul_left _ hm
  exact dist_bound x y ss (Int.mul_nonneg (Int.le_of_lt hm) hb) ha

private theorem fixedAxis (K : Kernel S) (scale d : Int) (U : Nat → S → Int)
    (ss : List S) (full : ∀ s, s ∈ ss) (hm : 0 < (K.W : Int)) (hd : 0 ≤ d)
    (base : U 0 = fun _ => 0)
    (pay : Within (K.W*d) (backup K scale (U 0)) (fun _ => 0))
    (N : Nat) (finite : ∀ n, n < N → ∀ s, K.W * U (n+1) s = backup K scale (U n) s)
    (n : Nat) (hn : n ≤ N) : dist (U n) (U 0) ss ≤ n*d := by
  induction n with
  | zero =>
    apply normalStep _ _ _ hm (by simp)
    intro s
    simp
  | succ n ih =>
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    apply normalStep _ _ _ hm
      (Int.add_nonneg (Int.mul_nonneg (Int.ofNat_nonneg n) hd) hd)
    have bound := (nonexpansive K scale ((dist_covers _ _ ss full).mono (ih (by omega)))).add pay
    rw [Int.mul_add]
    intro s
    simp only [finite n hn, base, Int.mul_zero] at bound ⊢
    exact bound s

private theorem geoAxis (K : Kernel S) (scale d : Int) (V : Nat → S → Int)
    (ss : List S) (full : ∀ s, s ∈ ss) (hm : 0 < (K.W : Int)) (hd : 0 ≤ d)
    (base : V 0 = fun _ => 0)
    (pay : Within (K.W*d) (backup K scale (V 0)) (fun _ => 0))
    {k e : Int} (hk : 0 < k) (he : 0 ≤ e)
    (J : Nat) (stages : ∀ j, j < J → ∀ s, K.W*((k+e)*V (j+1) s) =
      K.W*(k*V j s) + e*backup K scale (V (j+1)) s)
    (j : Nat) (hj : j ≤ J) : k*dist (V 0) (V j) ss ≤ j*e*d := by
  induction j with
  | zero =>
    apply dist_bound _ _ _ (by simp)
    intro s
    simp
  | succ j ih =>
    have rev : Within (K.W*d) (fun s => K.W*V 0 s) (backup K scale (V 0)) := by
      intro s
      have t := (pay s).symm
      simp only [base, Int.mul_zero] at t ⊢
      exact t
    have a := rev.add (nonexpansive K scale (dist_covers (V 0) (V (j+1)) ss full))
    rw [← Int.mul_add] at a
    have t := clockStep _ _ _ _ ss hm he (Int.le_of_lt hk) (dist_nonneg _ _ _)
      (Int.add_nonneg hd (dist_nonneg _ _ _)) (dist_covers _ _ ss full) a (stages j hj)
    have step := ih (by omega)
    rw [Int.add_mul, Int.mul_add e] at t
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_mul]
    omega

/-- From actual row minima to the fixed versus geometric error, with
only a finite rectangle of table equalities on a common grid. -/
theorem finite_geometric (K : Kernel S) (scale d : Int) (U V : Nat → S → Int)
    (ss : List S) (full : ∀ s, s ∈ ss) (hm : 0 < (K.W : Int)) (hd : 0 ≤ d)
    (E k : Nat) (hk : 0 < k)
    (start : U 0 = fun _ => 0) (same : V 0 = U 0)
    (pay : Within (K.W*d) (backup K scale (U 0)) (fun _ => 0))
    (finite : ∀ n, n < E → ∀ s, K.W * U (n+1) s = backup K scale (U n) s)
    (stages : ∀ j, j < k → ∀ s, K.W*(((k : Int)+E)*V (j+1) s) =
      K.W*((k : Int)*V j s) + (E : Int)*backup K scale (V (j+1)) s) :
    RareClock.sq ((k : Int)*dist (U E) (V k) ss) ≤
      RareClock.sq d * ((k : Int)*E*(k+E)) := by
  apply RareClock.matched (fun n j => (k : Int)*dist (U n) (V j) ss) d E k hk
  · exact fun _ _ _ _ => Int.mul_nonneg (Int.ofNat_nonneg _) (dist_nonneg _ _ _)
  · intro n hn
    rw [same]
    have t := Int.mul_le_mul_of_nonneg_left
      (fixedAxis K scale d U ss full hm hd start pay E finite n hn) (Int.ofNat_nonneg k)
    simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using t
  · intro j hj
    rw [← same]
    have t := geoAxis K scale d V ss full hm hd (same.trans start) (by rwa [same])
      (Int.ofNat_lt.mpr hk) (Int.ofNat_nonneg E) k stages j hj
    simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using t
  · intro n j hn hj
    have b := nonexpansive K scale (dist_covers (U n) (V (j+1)) ss full)
    have a : Within (K.W*dist (U n) (V (j+1)) ss)
        (fun s => K.W * U (n+1) s) (backup K scale (V (j+1))) := by
      intro s
      simp only [finite n hn]
      exact b s
    have t := clockStep _ _ _ _ ss hm (Int.ofNat_nonneg E) (Int.ofNat_nonneg k)
      (dist_nonneg _ _ _) (dist_nonneg _ _ _) (dist_covers _ _ ss full) a (stages j hj)
    have p := Int.mul_le_mul_of_nonneg_left t (Int.ofNat_nonneg k)
    simpa only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm,
      Int.mul_comm] using p

/-- A point (y,t) meeting the floor r is approximated by (u,v) up to
error e. Add weight e on (w,s), which beats the floor by h, to weight
h on (u,v). The result meets r and has a bounded ratio increase. -/
theorem repair {r e h y t u v w s M : Int}
    (hr : 0 < r) (he : 0 ≤ e) (hh : 0 < h) (hy : r ≤ y) (ht : 0 ≤ t)
    (hu : y ≤ u+e) (hv : v ≤ t+e) (hw : r+h ≤ w) (hs : s ≤ M) :
    (h+e)*r ≤ h*u+e*w ∧ 0 < h*u+e*w ∧
    y*(h*v+e*s) - t*(h*u+e*w) ≤ e*(h*(y+t)+M*y) := by
  have h1 := Int.mul_le_mul_of_nonneg_left (Int.le_trans hy hu) (Int.le_of_lt hh)
  have h2 := Int.mul_le_mul_of_nonneg_left hw he
  have good : (h+e)*r ≤ h*u+e*w := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_comm, Int.mul_assoc,
      Int.mul_left_comm] at h1 h2 ⊢
    omega
  refine ⟨good, Int.lt_of_lt_of_le (Int.mul_pos (by omega) hr) good, ?_⟩
  have a := Int.mul_le_mul_of_nonneg_left hv
    (Int.mul_nonneg (show 0 ≤ y by omega) (Int.le_of_lt hh))
  have b := Int.mul_le_mul_of_nonneg_left hs (Int.mul_nonneg (show 0 ≤ y by omega) he)
  have c := Int.mul_le_mul_of_nonneg_left hu (Int.mul_nonneg ht (Int.le_of_lt hh))
  have f := Int.mul_nonneg (Int.mul_nonneg ht he) (show 0 ≤ w by omega)
  simp only [Int.mul_add, Int.mul_comm, Int.mul_assoc, Int.mul_left_comm] at a b c f ⊢
  omega

end Routing.RateGeneral
