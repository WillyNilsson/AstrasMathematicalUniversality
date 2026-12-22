import V88.WalshBound

/-! The sign-template obstruction is quantitative under both errors.
It bounds the total product of the two uniform row and column budgets. -/
namespace V88.Relabel
open Finset
noncomputable section

theorem scalar {m x y e : ℝ} (z : ℤ)
    (hx : |x|+1+e < m) (hy : |y| ≤ e) (h : 1 = x + m * z + y) :
    1-e ≤ x := by
  obtain ⟨hl,hr⟩ := abs_le.mp hy
  have hm : 0 ≤ m := by linarith [abs_nonneg x]
  rcases lt_trichotomy z 0 with hz|hz|hz
  · have hh : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_left hh hm,le_abs_self x]
  · rw [hz,Int.cast_zero,mul_zero] at h
    linarith
  · have hh : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    linarith [mul_le_mul_of_nonneg_left hh hm,neg_le_abs x]

variable {r : ℕ} {S : Type} [Fintype S] (f : S → Weighted r)

theorem both_errors {m e : ℝ} (hm : (2:ℝ)^r * (1-e) + 1 + e ≤ m)
    (h : ∀ x y, ∃ (z : ℤ) (l : ℝ), |l| ≤ e ∧ 1 = output f x y + m*z + l) :
    (2:ℝ)^r * (1-e) ≤ total f := by
  by_contra! hlt
  apply hlt.not_ge
  apply required
  intro x y
  obtain ⟨z,l,hl,he⟩ := h x y
  apply scalar z _ hl he
  linarith [control f x y]

theorem bounded {m e b : ℝ} (hm : (2:ℝ)^r * (1-e) + 1 + e ≤ m)
    (h : ∀ x y, ∃ (z : ℤ) (l : ℝ), |l| ≤ e ∧ 1 = output f x y + m*z + l)
    (hb : ∀ s, (f s).cost ≤ b) :
    (2:ℝ)^r * (1-e) ≤ Fintype.card S * b := by
  apply (both_errors f hm h).trans
  calc
    _ ≤ ∑ _s : S, b := Finset.sum_le_sum fun s _ => hb s
    _ = _ := by simp

end
end V88.Relabel
