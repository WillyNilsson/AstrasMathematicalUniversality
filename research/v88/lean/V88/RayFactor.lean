import V88.RayProduct

/-! The finite loss bound when the expression charge is below the
joint available precision. All logarithms are natural. -/
namespace V88.Stable
open Real
noncomputable section

theorem exp_join {w : ℝ} (pos : 0 < w) (x y : ℝ) :
    exp (join w x y/w) = exp (x/w)+exp (y/w) := by
  rw [join_eq pos,mul_div_cancel_left₀ _ pos.ne',exp_log (by positivity)]

theorem trade {s y a d w : ℝ} (pos : 0 < w)
    (test : comparison w s y (s-d) a) :
    exp (-d/w) ≤ exp ((y-s)/w)+(1+exp ((y-s)/w))*exp (-a/w) := by
  have h := exp_le_exp.mpr (div_le_div_of_nonneg_right test pos.le)
  rw [exp_join pos,sub_eq_add_neg,add_div,exp_add] at h
  rw [sub_eq_add_neg,add_div,exp_add,exp_join pos] at h
  apply le_of_mul_le_mul_left _ (exp_pos (s/w))
  rw [sub_div,exp_sub]
  field_simp
  simpa only [neg_div,mul_add,mul_one,mul_div_cancel₀ _ (exp_pos _).ne'] using h

theorem ratio {s y a d w : ℝ} (pos : 0 < w)
    (test : comparison w s y (s-d) a) :
    (exp (-d/w)-exp (-a/w))/(1+exp (-a/w)) ≤ exp ((y-s)/w) := by
  rw [div_le_iff₀ (by positivity)]
  linarith [trade pos test]

theorem threshold_ratio {s y D B w : ℝ} (pw : 0 < w) (pb : 0 < B)
    (test : ∀ r : ℝ, 0 < r → comparison w s y (s-D/r) (B/r)) :
    (1-D/B)/(1+exp 1) ≤ exp ((y-s)/w) := by
  have h := trade pw (test (B/w) (div_pos pb pw))
  rw [show -(D/(B/w))/w = -D/B by field_simp,
      show -(B/(B/w))/w = -1 by field_simp,exp_neg (1:ℝ)] at h
  have m := mul_le_mul_of_nonneg_right h (exp_pos 1).le
  rw [← exp_add,add_mul,mul_assoc,inv_mul_cancel₀ (exp_pos _).ne',mul_one] at m
  rw [div_le_iff₀ (by positivity)]
  have l := add_one_le_exp (-D/B+1)
  rw [neg_div] at l m
  linarith

end
end V88.Stable
