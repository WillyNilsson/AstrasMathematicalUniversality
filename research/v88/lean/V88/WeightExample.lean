import V88.WeightZero

/-! Same rational rank and reduced rank, equal sum of exponents,
different prices for every positive finite rate. -/
namespace V88.Stable
open Real

theorem finite_gap {p t : ℝ} (p1 : 1 < p) (pt : 0 < t) :
    let x := exp (-(t * log p))
    log (1+x^2+x^2) < log (1+x+x^3) := by
  intro x
  have x0 : 0 < x := exp_pos _
  have x1 : x < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos pt (log_pos p1)))
  apply log_lt_log (by positivity)
  have := mul_pos x0 (pow_pos (sub_pos.mpr x1) 2)
  linarith

end V88.Stable
