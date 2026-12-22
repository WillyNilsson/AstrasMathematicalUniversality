import V88.BinaryControl

/-! Loss in a sum with three branches. Retain the contribution of
each deficit. The coefficient of the two wire deficits is uniform
even at places with no attenuation of the input. -/
namespace V88.OrderLog
open Real

theorem component {b x L : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (le : x ≤ L) :
    exp (-L/b) * x ≤ b * (1-exp (-x/b)) := by
  have e := mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg le) hb.le)) hx
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x/b)) (exp_pos (-x/b)).le
  rw [← exp_add,neg_div,neg_add_cancel,exp_zero] at h
  have k := mul_le_mul_of_nonneg_left h hb.le
  exact e.trans (by
    rw [← neg_div,mul_add,mul_one,mul_add,mul_left_comm b,mul_div_cancel₀ _ hb.ne'] at k
    linarith)

theorem log_cost {b A M X Y Z R : ℝ} (hb : 0 < b) (ha : 0 < A) (hm : 0 < M)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (cost : R ≤ b*log (A*X+M*Y+M*Z)) :
    A*(b*(1-X)) + M*(b*(1-Y)) + M*(b*(1-Z)) ≤
      (A+2*M)*(b*log (A+2*M)-R) := by
  have l := log_le_sub_one_of_pos
     (show 0 < (A*X+M*Y+M*Z)/(A+2*M) by positivity)
  rw [log_div (by positivity) (by positivity)] at l
  have h := mul_le_mul_of_nonneg_left l (show 0 ≤ A+2*M by positivity)
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity),mul_one] at h
  have t := mul_le_mul_of_nonneg_left h hb.le
  have v := mul_le_mul_of_nonneg_left cost (show 0 ≤ A+2*M by positivity)
  linarith only [t,v]

theorem lower {b A M x y z R L H s j K : ℝ} (hb : 0 < b) (ha : 0 < A) (hm : 0 < M)
    (hk : 0 ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (lx : x ≤ L) (ly : y ≤ H) (lz : z ≤ H)
    (hs : (A+2*M)*s ≤ K*A*exp (-L/b)) (hj : (A+2*M)*j ≤ K*M*exp (-H/b))
    (cost : R ≤ b*log (A*exp (-x/b)+M*exp (-y/b)+M*exp (-z/b))) :
    s*x+j*(y+z) ≤ K*(b*log (A+2*M)-R) := by
  have main := mul_le_mul_of_nonneg_left
    (log_cost hb ha hm (exp_pos _) (exp_pos _) (exp_pos _) cost) hk
  have e := mul_le_mul_of_nonneg_left (component hb hx lx) (mul_nonneg hk ha.le)
  have f := mul_le_mul_of_nonneg_left (component hb hy ly) (mul_nonneg hk hm.le)
  have g := mul_le_mul_of_nonneg_left (component hb hz lz) (mul_nonneg hk hm.le)
  apply le_of_mul_le_mul_left _ (show 0 < A+2*M by positivity)
  linarith only [main,e,f,g,mul_le_mul_of_nonneg_right hs hx,
      mul_le_mul_of_nonneg_right hj hy,mul_le_mul_of_nonneg_right hj hz]

end V88.OrderLog
