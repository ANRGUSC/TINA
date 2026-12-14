import Sea.Tandem

/-! A minimal entry to the two-buffer result. Physical capacities throughout. -/
namespace Tandem

/-- The conjunction adds no hidden requirement about how often the pressure
relay retries. Any reduction in drops here already suffices for both. -/
theorem both_iff {S K : Nat} (hs : 0 < S) (hk : 0 < K)
    (H n : Nat) (retry : Nat → Bool) :
    let p := drain (runWith S K H .pressure retry n)
    let t := drain (runWith S K H .tree retry n)
    (p.drops < t.drops ∧ Cheaper p t) ↔
      K < n ∧ K < min S (K+H) + min K (S-H) := by
  dsimp only
  rw [drops_lt_iff hs hk]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, (cheaper_iff hk (Nat.le_of_lt h.2) retry n).2 (Or.inl h.1)⟩

/-- S=K=11 and H=2, with no withheld retries at any nonempty relay. -/
theorem twenty_one :
    drain (runWith 11 11 2 .pressure (fun _ => true) 21) = ⟨20,1,59⟩ ∧
    drain (runWith 11 11 2 .tree (fun _ => true) 21) = ⟨11,10,53⟩ := by
  decide +kernel

/-- Making the source too small can reverse both rankings. -/
theorem small_source :
    let p := drain (runWith 1 3 0 .pressure (fun _ => true) 4)
    let t := drain (runWith 1 3 0 .tree (fun _ => true) 4)
    p = ⟨2,2,8⟩ ∧ t = ⟨3,1,11⟩ ∧ t.drops < p.drops ∧ Cheaper t p := by
  have h : drain (runWith 1 3 0 .pressure (fun _ => true) 4) = ⟨2,2,8⟩ ∧
           drain (runWith 1 3 0 .tree (fun _ => true) 4) = ⟨3,1,11⟩ := by decide +kernel
  dsimp only
  rw [h.1,h.2]
  unfold Cheaper
  decide

end Tandem
