import V88.GapSoft

/-! The derivative weights of a direct sum control the actual loss.
At zero width choose one maximizing child. -/
namespace V88.Stable
open Real Gap
noncomputable section

def join (w x y : ℝ) :=
  if 0 < w then y + w * soft ((x-y)/w) else max x y

def share (w x y : ℝ) :=
  if 0 < w then slope ((x-y)/w) else if y ≤ x then 1 else 0

def blend (p u v : ℝ) := p*u+(1-p)*v

theorem unit (w x y : ℝ) : 0 ≤ share w x y ∧ share w x y ≤ 1 := by
  unfold share
  split_ifs
  · unfold slope
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  · norm_num
  · norm_num

theorem join_eq {w : ℝ} (pos : 0 < w) (x y : ℝ) :
    join w x y = w*log (exp (x/w)+exp (y/w)) := by
  unfold join soft
  rw [ite_eq_left pos]
  have e : exp (x/w)+exp (y/w) = exp (y/w)*(1+exp ((x-y)/w)) := by
    rw [mul_add,mul_one,← exp_add,← add_div,add_sub_cancel,add_comm]
  rw [e,log_mul (by positivity) (by positivity),log_exp,mul_add,mul_div_cancel₀ _ pos.ne']

theorem tangent (w x y a b : ℝ) :
    join w x y - join w a b ≤ blend (share w x y) (x-a) (y-b) := by
  unfold join blend share
  by_cases h : 0 < w
  · simp only [ite_eq_left h]
    have t := mul_le_mul_of_nonneg_left (Gap.tangent ((a-b)/w) ((x-y)/w)) h.le
    rw [mul_add,mul_left_comm w (slope _),← sub_div,mul_div_cancel₀ _ h.ne'] at t
    linarith
  simp only [ite_eq_right h]
  split
  next k => rw [max_eq_left k]; linarith [le_max_left a b]
  next k => rw [max_eq_right (le_of_not_ge k)]; linarith [le_max_right a b]

theorem blend_mono {p a b x y : ℝ} (u : 0 ≤ p ∧ p ≤ 1)
    (l : a ≤ x) (r : b ≤ y) : blend p a b ≤ blend p x y :=
  add_le_add (mul_le_mul_of_nonneg_left l u.1)
    (mul_le_mul_of_nonneg_left r (sub_nonneg.mpr u.2))

end
end V88.Stable
