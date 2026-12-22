import V88.OrderLog

/-! Scale chosen using the target log coefficient. At other primes
only the common wire bound is required. -/
namespace V88.OrderLog
open Real Binary

theorem wire {b h u c K : ℝ} (hb : 0 < b) (hu : u ≤ h) (hc : 0 ≤ c)
    (hk : 0 ≤ K) (small : exp (h/b) ≤ 2) :
    (exp ((u-c)/b)+2*exp (h/b))*(K/6) ≤ K*exp (h/b)*exp (-h/b) := by
  have t := exp_le_exp.mpr (div_le_div_of_nonneg_right (show u-c ≤ h by linarith) hb.le)
  rw [mul_assoc K,← exp_add,neg_div,add_neg_cancel,exp_zero]
  linarith [mul_le_mul_of_nonneg_right (show exp ((u-c)/b)+2*exp (h/b) ≤ 6 by linarith) hk]

theorem share {b h u c d L a : ℝ} (hb : 0 < b) (hd : d ≤ c) (hi : c ≤ d+a) :
    (exp ((u-c)/b)+2*exp (h/b))*exp (-(a+L)/b) ≤
       denom b h d u * exp ((u-c)/b) * exp (-L/b) := by
  have ha : 0 ≤ a := by linarith
  have h1 : exp (-(a+L)/b) ≤ exp (-L/b) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hb.le)
  have h2 : exp (h/b) * exp (-(a+L)/b) ≤
      exp ((h+d-u)/b) * exp ((u-c)/b) * exp (-L/b) := by
    simp only [← exp_add]
    apply exp_le_exp.mpr
    field_simp
    linarith
  rw [denom]
  linarith only [h2,mul_le_mul_of_nonneg_left h1 (exp_pos ((u-c)/b)).le]

theorem calibrated {b h u c d x : ℝ} (hb : 0 < b) (hd : d ≤ c) (hx : 0 ≤ x) :
    denom b h d u * (response b h c u-response b h c (u-x)) ≤ x := by
  have f := support hb h c u (u-x)
  rw [show u-x-u = -x by ring,neg_div] at f
  have p := mul_le_mul_of_nonneg_left (show response b h c u-response b h c (u-x) ≤
        x/denom b h c u by linarith) (denom_pos b h d u).le
  apply p.trans
  rw [← mul_div_assoc,div_le_iff₀ (denom_pos _ _ _ _),mul_comm]
  apply mul_le_mul_of_nonneg_left _ hx
  unfold denom
  gcongr

theorem observe {b h u c d L a x y z R : ℝ} (hb : 0 < b) (hu : u ≤ h) (hc : 0 ≤ c)
    (small : exp (h/b) ≤ 2) (hd : d ≤ c) (hi : c ≤ d+a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (lx : x ≤ L) (ly : y ≤ h) (lz : z ≤ h)
    (cost : R ≤ b*log (exp ((u-x-c)/b)+exp ((h-y)/b)+exp ((h-z)/b))) :
    exp (-(a+L)/b)*x + (denom b h d u/6)*(y+z) ≤
         denom b h d u*(response b h c u - R) := by
  rw [response,add_comm (2*exp (h/b))]
  refine lower (s := exp (-(a+L)/b)) (j := denom b h d u/6) hb
    (exp_pos ((u-c)/b)) (exp_pos (h/b)) (denom_pos b h d u).le hx hy hz lx ly lz
    (share hb hd hi) (wire hb hu hc (denom_pos b h d u).le small) ?_
  simp only [← exp_add,show (u-c)/b+-x/b = (u-x-c)/b by ring,
      show h/b+-y/b = (h-y)/b by ring,show h/b+-z/b = (h-z)/b by ring]
  exact cost

theorem outside {b h u c K x y z R : ℝ} (hb : 0 < b) (hu : u ≤ h) (hc : 0 ≤ c)
    (small : exp (h/b) ≤ 2) (hk : 0 ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ly : y ≤ h) (lz : z ≤ h)
    (cost : R ≤ b*log (exp ((u-x-c)/b)+exp ((h-y)/b)+exp ((h-z)/b))) :
    K/6*(y+z) ≤ K*(response b h c u - R) := by
  rw [response,add_comm (2*exp (h/b))]
  have e := lower (s := 0) (j := K/6) (R := R) hb
    (exp_pos ((u-c)/b)) (exp_pos (h/b)) hk hx hy hz (le_refl x) ly lz
    (by rw [mul_zero]; positivity) (wire hb hu hc hk small)
  simp only [← exp_add,show (u-c)/b+-x/b = (u-x-c)/b by ring,
      show h/b+-y/b = (h-y)/b by ring,show h/b+-z/b = (h-z)/b by ring,
      zero_mul,zero_add] at e
  exact e cost

end V88.OrderLog
