import V88.Six

/-!
Numerical implication of the sparse construction. The price inequality
supplied as the hypothesis of conditional_bound is a hand proof.
-/

open Real

noncomputable section

namespace V88.Gain

def p : ℝ := ((2:ℝ)^20)⁻¹
def height := √(log 3 ^ 2 - log 2 ^ 2)
def side := √((1 + log 2 / log 3) / 2)
def radius := (1-log 2/height)/√2
def relay := log 3 + (log 2 + height)/√2
def entropy := -p*log p - (1-p)*log (1-p)
def saving := 2*radius*((1-side)*entropy-(1+side)*p*log 2)

private theorem height_range : 0.852347 < height ∧ height < 0.852347317 := by
  have two : 0.693147180 < log 2 ∧ log 2 < 0.693147181 :=
    ⟨by linarith [log_two_gt_d9],by linarith [log_two_lt_d9]⟩
  have three : 1.098612288 < log 3 ∧ log 3 < 1.098612289 :=
    ⟨by linarith [log_three_gt_d9],by linarith [log_three_lt_d9]⟩
  have lo : 0.852347^2 < log 3 ^ 2 - log 2 ^ 2 := by
    nlinarith [sq_lt_sq' (by linarith : -log 3 < 1.098612288) three.1,
      sq_lt_sq' (by linarith : -(0.693147181:ℝ) < log 2) two.2]
  have hi : log 3 ^ 2 - log 2 ^ 2 < 0.852347317^2 := by
    nlinarith [sq_lt_sq' (by linarith : -log 2 < 0.693147180) two.1,
      sq_lt_sq' (by linarith : -(1.098612289:ℝ) < log 3) three.2]
  unfold height
  exact ⟨lt_sqrt (by norm_num) |>.2 lo, sqrt_lt (by linarith) (by norm_num) |>.2 hi⟩

private theorem root : (1.414213562 : ℝ) < √2 ∧ √2 < 1.414214 := by
  constructor
  · exact (lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

theorem relay_upper : relay < 2.191441929 := by
  have h : (log 2 + height)/√2 < 2.191441929-1.098612289 := by
    apply (div_lt_iff₀ (by positivity : 0 < √(2:ℝ))).2
    linarith [root.1, height_range.2, log_two_lt_d9]
  unfold relay
  linarith [log_three_lt_d9]

private theorem radius_lower : 0.132 < radius := by
  have a : log 2/height < (0.81323 : ℝ) := by
    apply (div_lt_iff₀ (by linarith [height_range.1] : 0 < height)).2
    linarith [height_range.1, log_two_lt_d9]
  unfold radius
  apply (lt_div_iff₀ (by positivity : 0 < √(2:ℝ))).2
  linarith [root.2]

private theorem side_upper : side < 0.9031 := by
  have h : log 2/log 3 < 2*(0.9031:ℝ)^2-1 := by
    apply (div_lt_iff₀ (by positivity : 0 < log 3)).2
    linarith [log_three_gt_d9, log_two_lt_d9]
  unfold side
  apply (sqrt_lt (by positivity) (by norm_num)).2
  linarith

private theorem entropy_lower : p*(20*log 2 + (1-p)) ≤ entropy := by
  have hp : 0 < 1-p := by norm_num [p]
  have b : log p = -(20*log 2) := by rw [p, log_inv, log_pow]; norm_num
  have c := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hp.le
  unfold entropy
  rw [b]
  linarith

theorem saving_lower : 0.00000003 < saving := by
  have a := side_upper
  have q : 0 < p := by norm_num [p]
  have r : 0 < 1-p := by norm_num [p]
  have H := mul_le_mul_of_nonneg_left entropy_lower (by linarith : 0 ≤ 1-side)
  have s : 0.6931 < log 2 := by linarith [log_two_gt_d9]
  have k := mul_le_mul (by linarith : 19-21*(0.9031:ℝ) ≤ 19-21*side)
    s.le (by norm_num) (by linarith)
  have j := mul_le_mul_of_nonneg_right (by linarith : 1-(0.9031:ℝ) ≤ 1-side) r.le
  let c := p*((19-21*0.9031)*0.6931 + (1-0.9031)*(1-p))
  have b : c ≤ (1-side)*entropy-(1+side)*p*log 2 := by
    unfold c
    linarith [mul_le_mul_of_nonneg_left (add_le_add k j) q.le]
  have d : 2*0.132*c ≤ saving := by
    unfold saving
    exact mul_le_mul (by linarith [radius_lower] : 2*0.132 ≤ 2*radius)
      b (by norm_num [c,p]) (by linarith [radius_lower])
  exact lt_of_lt_of_le (by norm_num [c,p]) d

theorem conditional_bound (price : ℝ) (sparse : price ≤ relay-saving) : price < 2.1914419 := by
  linarith [relay_upper, saving_lower]

end V88.Gain
