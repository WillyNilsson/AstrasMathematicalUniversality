import V88.FirstTest

/-! Explicit bounds on the square when the remainder costs at most
the exact crossing. The hypotheses allow arbitrary high-letter size. -/
namespace V88.ReverseCut
open Real
noncomputable section

variable {u p : Fin 3 → ℝ} {a L d W : ℝ}

theorem loss (hW : 0 < W) (ha : 0 < a) (h : a ≤ exp 1 * exp (-d/W)) :
    d ≤ W*(1-log a) := by
  rw [← exp_add, ← log_le_iff_le_exp ha] at h
  have t := (le_div_iff₀ hW).mp (show log a-1 ≤ -d/W by linarith)
  linarith

theorem relative (hu : ∀ i, 0 ≤ u i) (hp : ∀ i, 0 ≤ p i) (hs : survives u p)
    (hL : 0 < L) (herr : u 1 < 1) (hm : exp (-L)*u 0 ≤ (1-u 1)/2) (hl : p 1 ≤ 1) :
    (1-u 1)/(4*L) ≤ exp 1*p 0 := by
  apply square hu hp hs (neg_nonpos.mpr hL.le) _ hl
  have id : (1-u 1)/(4*L)*(-L) = -(1-u 1)/4 := by field_simp
  rw [id]
  exact lt_of_lt_of_le (by linarith) (Real.add_one_le_exp _)

theorem power (hu : ∀ i, 0 ≤ u i) (hp : ∀ i, 0 ≤ p i) (hs : survives u p)
    {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) (hL : 0 < L)
    (hsize : log 4 < δ*L) (herr : u 1 ≤ exp (-(δ*L))) (hm : u 0 ≤ exp (K*L))
    (hl : p 1 ≤ 1) : δ/(2*(K+δ)) ≤ exp 1*p 0 := by
  let t := -(δ*L)/2
  have u' := mul_le_mul_of_nonneg_left hm (exp_pos (-((K+δ)*L))).le
  rw [← exp_add,show -((K+δ)*L)+K*L = -(δ*L) by ring] at u'
  have gap : log 2 < δ*L/2 := by
    have e : log 4 = 2*log 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]
      norm_num
    linarith
  apply square hu hp hs (neg_nonpos.mpr (mul_pos (add_pos_of_nonneg_of_pos hK hδ) hL).le) _ hl
  rw [show δ/(2*(K+δ)) * (-((K+δ)*L)) = t by unfold t; field_simp]
  refine (add_le_add u' herr).trans_lt ?_
  rw [← two_mul, ← exp_log (by norm_num : (0 : ℝ)<2), ← exp_add, exp_lt_exp]
  unfold t
  linarith

end
end V88.ReverseCut
