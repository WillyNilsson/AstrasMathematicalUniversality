import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Strict supply at a polygon vertex using the largest possible score. -/

namespace V88.Readings

theorem floor_point {y h t c d η : ℝ} (ht : 0 < t) (hct : t < c)
    (he : 0 < η) (hd : max ((y-h)/t) 0 ≤ d) :
    (c*y-t*(h+c*(d+η)))/(c-t) < h := by
  apply (div_lt_iff₀ (sub_pos.mpr hct)).mpr
  have hc := ht.trans hct
  have hr := (div_le_iff₀ ht).mp ((le_max_left _ _).trans hd)
  have he' := mul_pos hc (mul_pos ht he)
  nlinarith [mul_le_mul_of_nonneg_left hr hc.le]

theorem floor_interp {y h t c d η : ℝ} (ht : 0 < t) (hct : t < c) :
    let q := h + c*(d+η)
    let w := (c*y-t*q)/(c-t)
    (1-t/c)*w+(t/c)*q=y := by
  dsimp only
  have hc := (ht.trans hct).ne'
  have hn := (sub_pos.mpr hct).ne'
  field_simp
  rw [sub_add_cancel]

theorem stage {y h t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    1/r < max ((y-h)/t) 0 ↔ r*y-h*r > t := by
  rw [lt_max_iff, or_iff_left (not_lt.mpr (one_div_pos.mpr hr).le), div_lt_div_iff₀ hr ht]
  constructor <;> intro H <;> nlinarith

end V88.Readings
