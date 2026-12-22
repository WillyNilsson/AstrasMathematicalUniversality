import V88.GapSoft

/-! Two ordinary binary summands price a high power of a product.
The inequality holds separately for each unpinned price. -/
namespace V88.Binary
open Real
noncomputable section

theorem shrink {x : ℝ} (l : 0 ≤ x) (h : x ≤ 1) (n : ℕ) :
    1-x^n ≤ n*(1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have u := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ l h (n := n))) (sub_nonneg.mpr h)
    linarith

theorem two {x y A M : ℝ} (a : 0 ≤ A) (hx : 0 ≤ x) (ux : x ≤ 1)
    (hy : 0 ≤ y) (uy : y ≤ 1) {n : ℕ} (h : n*A ≤ M) :
    A+M*x+M*y ≤ 2*M+A*(x*y)^n := by
  have t := shrink (mul_nonneg hx hy) ((mul_le_of_le_one_left hy ux).trans uy) n
  have l : 1-x*y ≤ (1-x)+(1-y) := by
    linarith [mul_nonneg (sub_nonneg.mpr ux) (sub_nonneg.mpr uy)]
  have g : 1-(x*y)^n ≤ n*((1-x)+(1-y)) :=
    t.trans (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _))
  have p := mul_le_mul_of_nonneg_left g a
  have q := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ (1-x)+(1-y))
  linarith

def response (b h c x : ℝ) :=
  b*log (2*exp (h/b)+exp ((x-c)/b))

theorem active {b h c x : ℝ} {n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (hc : x+b*log n ≤ h+c) :
    n*exp ((x-c)/b) ≤ exp (h/b) := by
  have he := exp_le_exp.mpr (by field_simp; linarith :
    log n+(x-c)/b ≤ h/b)
  rwa [exp_add,exp_log (by positivity)] at he

theorem bound {b h c x u v : ℝ} {n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (hc : x+b*log n ≤ h+c) (hu : u ≤ h) (hv : v ≤ h) :
    b*log (exp ((x-c)/b)+exp (u/b)+exp (v/b)) ≤
      response b h c (x-n*(2*h-u-v)) := by
  have e := two (exp_pos _).le (exp_pos ((u-h)/b)).le
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hb.le))
    (exp_pos ((v-h)/b)).le
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) hb.le))
    (active hb hn hc)
  rw [← exp_add,← exp_add,← exp_add,← exp_nat_mul,← exp_add,
      show h/b+(u-h)/b = u/b by ring, show h/b+(v-h)/b = v/b by ring,
      show (x-c)/b+n*((u-h)/b+(v-h)/b) = (x-n*(2*h-u-v)-c)/b by ring] at e
  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) e) hb.le

end
end V88.Binary
