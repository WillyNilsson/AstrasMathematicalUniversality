import V88.MarkerMass

/-! A direct sum with a unit determines the missing absolute
scale. The row probabilities then give the original log prices. -/
namespace V88.Marker
open Real
noncomputable section

def uptake (z : ℝ) := z/(1+z)

theorem odds {z : ℝ} (pos : 0 < z) :
    uptake z / (1-uptake z) = z := by
  have l : 1-uptake z = 1/(1+z) := by
    unfold uptake
    field_simp
    ring
  rw [l,uptake]
  field_simp

theorem absolute {w z : ℝ} (width : 0 < w) (pos : 0 < z)
    {x r c : ℝ} (row : r = exp (x/w)/z) (scale : c = uptake z) :
    w*log ((c/(1-c))*r) = x := by
  rw [scale,odds pos,row,mul_div_cancel₀ _ pos.ne',log_exp,mul_div_cancel₀ _ width.ne']

theorem error {l x u w : ℝ} (width : 0 < w)
    (low : 0 < l) (le : l ≤ x) (hi : x ≤ u) :
    0 ≤ w*log x-w*log l ∧ w*log x-w*log l ≤ w*((u-l)/l) := by
  rw [← mul_sub]
  refine ⟨mul_nonneg width.le (sub_nonneg.mpr (log_le_log low le)),?_⟩
  apply mul_le_mul_of_nonneg_left _ width.le
  rw [← log_div (low.trans_le le).ne' low.ne',sub_div,div_self low.ne']
  exact (log_le_sub_one_of_pos (div_pos (low.trans_le le) low)).trans
    (sub_le_sub_right (div_le_div_of_nonneg_right hi low.le) _)

end
end V88.Marker
