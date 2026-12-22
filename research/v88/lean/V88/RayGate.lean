import V88.RayTree

/-! The second summand in the local sum is bounded by the ordinary
price of the difference, with a penalty for the precision. -/
namespace V88.Stable
open Real Gap
noncomputable section

def comparison (w s y p a : ℝ) := p ≤ join w y (join w s y - a)

theorem top {w : ℝ} (pos : 0 ≤ w) (x y : ℝ) : join w x y ≤ max x y + w * log 2 := by
  rcases pos.eq_or_lt with h|h
  · simp [← h,join]
  rw [join,ite_eq_left h]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (ceiling _).2 h.le) _).trans ?_
  rw [mul_add,mul_max_of_nonneg _ _ h.le,mul_zero,mul_div_cancel₀ _ h.ne',
      ← add_assoc,← max_add_add_left,add_sub_cancel,add_zero]

theorem gate {s y p a w d : ℝ} (hw : 0 ≤ w) (nn : 0 ≤ d) (low : s-p ≤ d)
    (test : comparison w s y p a) :
    s ≤ y+d+w*log 2 ∨ a ≤ d+2*(w*log 2) := by
  have t := test.trans (top hw _ _)
  have z := top hw s y
  by_cases h : s ≤ y
  · rw [max_eq_right h] at z
    rcases le_total (join w s y - a) y with b|b
    · rw [max_eq_left b] at t; left; linarith
    left; linarith [mul_nonneg hw (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  rw [max_eq_left (le_of_not_ge h)] at z
  rcases le_total (join w s y - a) y with b|b
  · rw [max_eq_left b] at t; left; linarith
  rw [max_eq_right b] at t
  right
  linarith

end
end V88.Stable
