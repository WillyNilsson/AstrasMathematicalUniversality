import V88.BinaryLimit

/-! A lower bound uniform in the price. It suffices to integrate
this bound before taking limits of optimizing tuples. -/
namespace V88.Binary
open Real
noncomputable section

theorem paid {b h c H x u v Y L q : ℝ} {n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (hc : H+b*log n ≤ h+c) (hx : x ≤ H) (hu : u ≤ h) (hv : v ≤ h)
    (cost : 0 ≤ q) (cap : H-x+q ≤ L) (le : q ≤ n*(2*h-u-v))
    (report : Y ≤ b*log (exp ((x-c)/b)+exp (u/b)+exp (v/b))) :
    theta b h c H L n*(H-x+q) ≤ scale n*(response b h c H-Y) := by
  have t := report.trans (bound hb hn (by linarith : x+b*log n ≤ h+c) hu hv)
  have f := above (h := h) (c := c) (H := H) (n := n) hb
    (by linarith : 0 ≤ H-x+q) (by linarith : 0 ≤ L)
  rw [min_eq_left cap] at f
  refine f.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (scale_pos _).le)
  exact t.trans (increasing hb h c (by linarith))

theorem fee_control {b h c H x u v Y L d s : ℝ} {n j : ℕ}
    (hb : 0 < b) (hn : 0 < n) (hc : H+b*log n ≤ h+c)
    (hx : x ≤ H) (hu : u ≤ h) (hv : v ≤ h)
    (hd : 0 ≤ d) (cap : H-x+j*d ≤ L) (hj : j ≤ n) (mon : d ≤ 2*h-u-v)
    (read : Y ≤ b*log (exp ((x-c)/b)+exp (u/b)+exp (v/b)))
    (hs : s ≤ theta b h c H L n) :
    s*(H-x+j*d) ≤ scale n*(response b h c H-Y) := by
  have e := paid hb hn hc hx hu hv (mul_nonneg (Nat.cast_nonneg j) hd) cap
    (mul_le_mul (Nat.cast_le.mpr hj) mon hd (Nat.cast_nonneg _)) read
  exact (mul_le_mul_of_nonneg_right hs (add_nonneg (sub_nonneg.mpr hx) (mul_nonneg (Nat.cast_nonneg _) hd) : 0 ≤ H-x+j*d)).trans e

end
end V88.Binary
