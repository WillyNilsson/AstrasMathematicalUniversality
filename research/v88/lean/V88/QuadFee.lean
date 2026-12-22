import V88.QuadAll

/-! The number of pairs of counts allowed by the general rule costs
at most twice the logarithm of the leaf length plus one, times the
binary tree fee. -/
namespace V88.GridPrice
open Finset Tile Real
noncomputable section

theorem floor_cost (h L : ℕ) (hl : 1 ≤ L) :
    log ((2:ℝ)^h*L+1) ≤ (h+1:ℝ)*log (L+1:ℝ) := by
  have one : (1:ℝ) ≤ L := by exact_mod_cast hl
  have h1 : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have pl : 0 < (2:ℝ)^h*L+1 := by positivity
  calc
    _ ≤ log (2^h*(L+1:ℝ)) := log_le_log pl (by linarith)
    _ ≤ log ((L+1:ℝ)^h*(L+1:ℝ)) := by
      apply log_le_log (by positivity)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by positivity)
    _ = _ := by
      rw [← pow_succ,Real.log_pow]
      push_cast
      rfl

theorem fee_bound {h L m : ℕ} (hl : 1 ≤ L) (hm : 0 < m)
    (le : m ≤ (2^h*L+1)^2) {r : ℝ} (pr : 0 ≤ r) :
    4*r*2^((h+1)/2)*log m ≤ (2*r*log (L+1:ℝ))*fee h := by
  have le' : (m:ℝ) ≤ ((2:ℝ)^h*L+1)^2 := by exact_mod_cast le
  have t := log_le_log (by positivity) le'
  rw [Real.log_pow] at t
  push_cast at t
  have e : log m ≤ 2*((h+1:ℝ)*log (L+1:ℝ)) := by linarith [floor_cost h L hl]
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left e
    (show 0 ≤ 4*r*(2:ℝ)^((h+1)/2) by positivity)]

end
end V88.GridPrice
