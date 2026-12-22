import V88.PairProduct

/-! No odd-residue lifting, and no depth of four at a place above two. -/
namespace V88.Pairing
open Matrix
noncomputable section

variable {K Γ Z H I : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Z] [DecidableEq Z] [Nonempty Z]
  [Fintype H] (v : Valuation K Γ) {r : Γ}

theorem finite_depth (hr : r < 1)
    (T : Z → H → Matrix I I K) (A : Double Z K)
    (B : Matrix (Z ⊕ Z) (H ⊕ H) K) (C D : Double I K)
    (hu : ∀ i j, size v (localMaps A B C D (productW T) i j - if i = j then 1 else 0) ≤ r) :
    v 2 < 1 ∧ ((2:K) ≠ 0 → v 4 < r) := by
  have he := binary_product v hr T A B C D hu
  rw [show (8:K) = 2^3 by ring,map_pow] at he
  have h2 : v 2 < 1 := by
    have hlt : (v 2)^3 < 1 := he.trans_lt (pow_lt_one₀ zero_le hr (by decide))
    by_contra! h
    exact hlt.not_ge (one_le_pow₀ h)
  refine ⟨h2,fun hn => ?_⟩
  have hp := v.pos_iff.mpr hn
  by_contra! h
  rw [show (4:K) = 2^2 by ring,map_pow] at h
  have hs := he.trans (pow_le_pow_left₀ zero_le h 2)
  rw [← pow_mul,show (2:ℕ)*2 = 3+1 by decide,pow_succ _ 3] at hs
  exact (mul_lt_of_lt_one_right (pow_pos hp _) h2).not_ge hs

theorem unramified (hr : r < 1)
    (T : Z → H → Matrix I I K) (A : Double Z K)
    (B : Matrix (Z ⊕ Z) (H ⊕ H) K) (C D : Double I K)
    (hu : ∀ i j, size v (localMaps A B C D (productW T) i j - if i = j then 1 else 0) ≤ r)
    (discrete : r < v 2 → r ≤ v 4) : v 2 ≤ r := by
  by_contra! h
  have hn := v.pos_iff.mp (lt_of_le_of_lt zero_le h)
  exact ((finite_depth v hr T A B C D hu).2 hn).not_ge (discrete h)

end
end V88.Pairing
