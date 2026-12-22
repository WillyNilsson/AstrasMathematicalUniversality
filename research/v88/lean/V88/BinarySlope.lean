import V88.BinaryGain

/-! Scale control for the two binary observations by supporting lines.
No derivative interchange or compactness theorem is needed here. -/
namespace V88.Binary
open Real
noncomputable section

def denom (b h c x : ℝ) := 1+2*exp ((h+c-x)/b)
def shift (b h c x : ℝ) := (x-c-h)/b-log 2

theorem denom_pos (b h c x : ℝ) : 0 < denom b h c x := by unfold denom; positivity

theorem sigmoid (b h c x : ℝ) :
    Gap.slope (shift b h c x) = 1/denom b h c x := by
  have t : denom b h c x = 1+exp (-(shift b h c x)) := by
    rw [shift,neg_sub,show log 2-(x-c-h)/b = log 2+(h+c-x)/b by ring,exp_add,
        exp_log (by norm_num : (0:ℝ) < 2),denom]
  rw [t,exp_neg,Gap.slope]
  field_simp
  ring

theorem form {b : ℝ} (hb : 0 < b) (h c x : ℝ) :
    response b h c x = b*log 2+h+b*Gap.soft (shift b h c x) := by
  have e : 2*exp (h/b)+exp ((x-c)/b) =
      (2*exp (h/b))*(1+exp (shift b h c x)) := by
    rw [mul_add,mul_one,← exp_log (show (0:ℝ)<2 by norm_num)]
    rw [← exp_add,← exp_add]
    congr 2
    unfold shift
    ring
  rw [response,e,log_mul (by positivity) (by positivity),
    log_mul (by norm_num : (2:ℝ) ≠ 0) (exp_pos _).ne',log_exp,Gap.soft,
    mul_add,mul_add,mul_div_cancel₀ _ hb.ne']

theorem support {b : ℝ} (hb : 0 < b) (h c x y : ℝ) :
    (y-x)/denom b h c x ≤ response b h c y-response b h c x := by
  have k := Gap.tangent (shift b h c y) (shift b h c x)
  rw [sigmoid,show shift b h c y-shift b h c x = (y-x)/b by unfold shift; ring] at k
  have p := mul_le_mul_of_nonneg_left k hb.le
  rw [mul_add,mul_left_comm b (1/denom b h c x),mul_div_cancel₀ _ hb.ne'] at p
  rw [form hb,form hb]
  rw [one_div,inv_mul_eq_div] at p
  linarith

end
end V88.Binary
