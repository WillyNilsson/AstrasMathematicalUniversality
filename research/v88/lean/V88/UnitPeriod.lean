import V88.UnitReach

/-! If the short readings have no common modulus, one value
congruent to one is attainable before the first full period. -/
namespace V88.UnitRow
open Finset
noncomputable section

theorem soon {A : ℕ → Set ℤ} (mon : Monotone A) (zero : 0 ∈ A 0)
    (step : ∀ n z x, z ∈ A 1 → x ∈ A n → z+x ∈ A (n+1))
    (minus : ∀ z ∈ A 1, -z ∈ A 1)
    (test : ∀ p : ℕ, 2 ≤ p → ∃ z ∈ A 1, ¬ (p:ℤ) ∣ z)
    {m : ℕ} (hm : 0 < m) :
    ∃ n < m, ∃ z ∈ A n, z ≡ 1 [ZMOD m] := by
  obtain ⟨n,lt,sub⟩ := stable mon zero hm
  let P (v : ℤ) := ∃ z ∈ A n, z ≡ v [ZMOD m]
  have first : P 0 := ⟨0,mon (Nat.zero_le n) zero,Int.ModEq.refl _⟩
  have act (z : ℤ) (hz : z ∈ A 1) (v) (hv : P v) : P (z+v) := by
    obtain ⟨x,hx,e⟩ := hv
    let r : ℤ := (z+x) % m
    have d : 0 < (m:ℤ) := by omega
    have range : 0 ≤ r ∧ r < m := ⟨Int.emod_nonneg _ d.ne',Int.emod_lt_of_pos _ d⟩
    have eq : z+x ≡ r [ZMOD m] := (Int.emod_emod _ _).symm
    obtain ⟨_,u,hu,eu⟩ := member.mp (sub (member.mpr ⟨range,z+x,step n z x hz hx,eq⟩))
    exact ⟨u,hu,eu.trans (eq.symm.trans (e.add_left z))⟩
  have last : P 1 := AddSubgroup.closure_induction_left (p := fun v _ => P v)
    first (fun z hz v _ => act z hz v) (fun z hz v _ => act (-z) (minus z hz) v)
    (one_mem (A 1) test)
  exact ⟨n,lt,last⟩

end
end V88.UnitRow
