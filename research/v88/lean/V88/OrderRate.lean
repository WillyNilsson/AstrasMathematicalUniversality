import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two nontrivial singular values in the reference calculation
are 1 and p^(-3). This is only the numerical cut. -/
namespace V88.OrderRate
open Real
open scoped goldenRatio

theorem cubic {z : ℝ} (hz : 1 < z) :
    2 / (1 + (z^3)⁻¹) ≤ z ↔ φ ≤ z := by
  have p : 0 < z := by linarith
  rw [div_le_iff₀ (by positivity : 0 < 1+(z^3)⁻¹)]
  have fac : z*(1+(z^3)⁻¹)-2 = (z-1)/z^2*(z+φ-1)*(z-φ) := by
    have h : (z+φ-1)*(z-φ) = z^2-z-1 := by
      linear_combination -goldenRatio_sq
    rw [mul_assoc,h]
    field_simp
    ring
  have pos : 0 < (z-1)/z^2*(z+φ-1) :=
    mul_pos (div_pos (by linarith) (by positivity)) (by linarith [goldenRatio_pos])
  rw [← sub_nonneg,fac,mul_nonneg_iff_of_pos_left pos,sub_nonneg]

theorem cut {a g : ℝ} (ha : 0 < a) (hg : 0 < g) :
    g*log (2 / (1+exp (-(3*a)/g))) ≤ a ↔ g*log φ ≤ a := by
  have h : exp (-(3*a)/g) = (exp (a/g)^3)⁻¹ := by
    rw [show -(3*a)/g = -((3:ℕ)*(a/g)) by push_cast; ring,exp_neg,exp_nat_mul]
  rw [mul_comm,← le_div_iff₀ hg,log_le_iff_le_exp (by positivity),h,
      cubic (one_lt_exp_iff.mpr (div_pos ha hg)),← log_le_iff_le_exp goldenRatio_pos,
      le_div_iff₀ hg,mul_comm]

end V88.OrderRate
