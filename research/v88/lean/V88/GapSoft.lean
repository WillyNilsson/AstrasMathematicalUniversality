import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scale a binary direct sum by its positive width. The resulting
scalar response is log (1 + exp x). -/
namespace V88.Gap
open Real
noncomputable section

def soft (x : ℝ) := log (1+exp x)
def slope (x : ℝ) := exp x/(1+exp x)

theorem strict {x y : ℝ} (ne : x ≠ y) :
    soft y + slope y*(x-y) < soft x := by
  let z := slope y*(x-y)
  have hz : z ≠ 0 := mul_ne_zero (show slope y ≠ 0 by unfold slope; positivity)
    (sub_ne_zero.mpr ne)
  have e : (1+exp y)*z = exp y*(x-y) := by
    rw [show z = slope y*(x-y) from rfl,← mul_assoc,slope,mul_div_cancel₀ _ (by positivity)]
  have l := Real.add_one_lt_exp (neg_ne_zero.mpr hz)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y-z)) (exp_pos y).le
  have g : 1+exp y < exp (-z) + exp y * exp (x-y-z) := by linarith
  rw [← exp_add,show y+(x-y-z) = x + -z by ring, exp_add x,← one_add_mul,exp_neg,← div_eq_mul_inv] at g
  have f := (lt_div_iff₀ (exp_pos z)).mp g
  have r := log_lt_log (by positivity) f
  rw [log_mul (by positivity) (exp_pos z).ne',log_exp] at r
  exact r

theorem tangent (x y : ℝ) : soft y + slope y*(x-y) ≤ soft x := by
  by_cases ne : x = y
  · simp [ne]
  exact (strict ne).le

theorem ceiling (x : ℝ) : max x 0 ≤ soft x ∧ soft x ≤ max x 0 + log 2 := by
  constructor
  · apply max_le
    · simpa [soft] using log_le_log (exp_pos x) (le_add_of_nonneg_left zero_le_one)
    exact log_nonneg (le_add_of_nonneg_right (exp_pos _).le)
  have u := exp_le_exp.mpr (le_max_left x 0)
  have v := exp_le_exp.mpr (le_max_right x 0)
  rw [exp_zero] at v
  have h : 1+exp x ≤ exp (max x 0)*2 := by linarith
  simpa [soft,log_mul (exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0)] using
    log_le_log (by positivity) h

end
end V88.Gap
