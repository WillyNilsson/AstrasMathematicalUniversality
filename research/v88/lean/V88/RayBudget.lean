import V88.RayUniform

/-! A bound on the unscaled losses gives a sharp sufficient
threshold. The family of possible leaves can be infinite. -/
namespace V88.Stable
open V88.Stable.Tree
noncomputable section

variable {ι : Type*}

theorem budget {f d : ι → ℝ} {p : ℝ → ι → ℝ} {A c ε : ℝ}
    (cap : ∀ r : ℝ, 0 < r → ∀ i, r*(f i - p r i) ≤ d i)
    (pa : 0 ≤ A) (lt : A < c) (pos : 0 < ε) (W : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : Tree ι, ∀ w y b : ℝ,
      0 ≤ w → w ≤ W → c*n ≤ b → charge f d t ≤ A*n →
      Test f p t w y b → val f t ≤ y+ε*n := by
  let r := A/ε+1
  have pr : 0 < r := by unfold r; positivity
  have lo : A/r < ε := (div_lt_iff₀ pr).mpr (by
    unfold r
    rw [mul_add,mul_div_cancel₀ _ pos.ne']
    linarith)
  have hi : r*(A/r) < c := by rw [mul_div_cancel₀ _ pr.ne']; exact lt
  obtain ⟨N,h⟩ := threshold (f := f) (p := p r) (W := W)
    (div_nonneg pa pr.le) pr lo hi
  refine ⟨N,fun n hn t w y b hw room big small test =>
    h n hn t w y b hw room big ?_ (test r pr)⟩
  apply le_of_mul_le_mul_left _ pr
  rw [← mul_assoc,mul_div_cancel₀ _ pr.ne',← scale]
  exact (mono f (cap r pr) t).trans small

end
end V88.Stable
