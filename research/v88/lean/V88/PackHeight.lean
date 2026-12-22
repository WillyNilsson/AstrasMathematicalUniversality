import V88.PackRead

/-! Dyadic height controls both denominators and ordinary magnitudes. -/
namespace V88.Pack
open Finset
noncomputable section

def Height (H : ℕ) (u : ℝ) : Prop :=
  |u| ≤ 2^H ∧ ∃ t : ℕ, t ≤ H ∧ ∃ z : ℤ, (2:ℝ)^t * u = z

theorem zero (H : ℕ) : Height H 0 :=
  ⟨by simp,0,by omega,0,by simp⟩

theorem shift (L t j : ℕ) (hj : j < t) : Height (L*t) (2^((L*j):ℕ)) := by
  refine ⟨?_,0,by omega,2^(L*j),by simp⟩
  rw [abs_of_pos (by positivity : 0 < (2:ℝ)^(L*j))]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hj.le)

theorem encoded (L d t : ℕ) (hL : 0 < L) (hd : d ≤ L)
    (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ 1) : Height (L*t) (encode L d t u) := by
  cases t with
  | zero => simpa [encode,value] using zero 0
  | succ t =>
    constructor
    · rw [encode,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^d)]
      apply (div_le_div_of_nonneg_right (size hL (small d u hu) (t+1))
        (by positivity : 0 ≤ (2:ℝ)^d)).trans
      rw [pow_succ,mul_div_cancel_left₀ _ (by positivity)]
      have hh : 1 ≤ L*(t+1) := Nat.mul_pos hL (Nat.succ_pos t)
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh
    · obtain ⟨z,hz⟩ := integer L (digit d u) t
      refine ⟨L*t+d,by rw [Nat.mul_succ]; omega,z,?_⟩
      rw [encode,pow_add,← hz]
      field_simp

end
end V88.Pack
