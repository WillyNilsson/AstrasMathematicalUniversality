import V88.ReadEquiv

/-! Scale-free comparison at exponential budgets. The ranks are
ordinary rational ranks, the constants involve no alphabet sizes. -/
namespace V88.ReadRank
open Real
noncomputable section

theorem upper {A s h : ℝ} (pa : log 3 ≤ A) (ps : 0 ≤ s) (ph : 0 ≤ h)
    {b H : ℕ} (le : (b:ℝ) ≤ exp (s*A)) (height : (H:ℝ) ≤ exp (h*A)) :
    2*((b:ℝ)*b*H)+1 ≤ exp ((1+s+s+h)*A) := by
  have ap : 0 < A := lt_of_lt_of_le (log_pos (by norm_num)) pa
  have t := mul_le_mul (mul_le_mul le le (by positivity) (exp_pos _).le) height
    (by positivity) (by positivity)
  have f : (3:ℝ) ≤ exp A := (log_le_iff_le_exp (by norm_num)).mp pa
  have id : exp ((1+s+s+h)*A) = exp A*(exp (s*A)*exp (s*A)*exp (h*A)) := by
    rw [← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  have l : 1 ≤ exp (s*A)*exp (s*A)*exp (h*A) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity)) (one_le_exp (by positivity)))
      (one_le_exp (by positivity))
  rw [id]
  linarith only [t,l,mul_le_mul_of_nonneg_right f (zero_le_one.trans l)]

theorem rate {A s h : ℝ} (pa : log 3 ≤ A) (ps : 0 ≤ s) (ph : 0 ≤ h)
    {b H r k : ℕ} (le : (b:ℝ) ≤ exp (s*A)) (ge : exp (s*A) ≤ b+1)
    (height : (H:ℝ) ≤ exp (h*A)) (cmp : (b+1)^k ≤ (2*(b*b*H)+1)^r) :
    s*k ≤ (1+s+s+h)*r := by
  have ap : 0 < A := lt_of_lt_of_le (log_pos (by norm_num)) pa
  have f := pow_le_pow_left₀ (exp_pos _).le ge k
  have e := pow_le_pow_left₀ (by positivity) (upper pa ps ph le height) r
  have wide := f.trans (le_trans (by exact_mod_cast cmp) e)
  rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp] at wide
  apply (mul_le_mul_iff_right₀ ap).mp
  linarith only [wide]

end
end V88.ReadRank
