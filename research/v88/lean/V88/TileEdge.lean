import V88.TileBoard

/-! Bring the outer ends to the four unit-axis sites with the true
length of each of the 4m connectors. -/
namespace V88.Tile
open Finset
noncomputable section

def edges (m : ℕ) (u r : ℝ) :=
  ∑ i ∈ range m, 4*u*Real.sqrt ((1-m*r)^2+(Shift.center r m i)^2)

theorem edge_sum (m : ℕ) {u r : ℝ} (hu : 0 ≤ u) (hr : m*r < 1) :
    edges m u r ≤ m*u*(4*(1-m*r)+2*r^2*((m:ℝ)^2-1)/(3*(1-m*r))) := by
  let w := 1-m*r
  have p : 0 < w := sub_pos.mpr hr
  have hs (i : ℕ) :
      4*u*Real.sqrt (w^2+(Shift.center r m i)^2) ≤
        2*u*(2*w+(Shift.center r m i)^2/w) := by
    linarith only [mul_le_mul_of_nonneg_left (Shift.bend p (Shift.center r m i))
       (show 0 ≤ 2*u by positivity)]
  refine le_trans (sum_le_sum (s := range m) fun i _ => hs i) ?_
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,Shift.centers_sq,mul_inv_rev]
  unfold w
  exact le_of_eq (by ring)

theorem edge_simple (m : ℕ) {u r g : ℝ} (hu : 0 ≤ u) (hr : g < 1)
    (hg : m*r = g) :
    edges m u r ≤ m*u*(4*(1-g)+2*g^2/(3*(1-g))) := by
  refine le_trans (edge_sum m hu (hg.trans_lt hr)) ?_
  rw [hg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) (sub_nonneg.mpr hr.le))
  rw [← hg]
  linarith only [sq_nonneg r]

end
end V88.Tile
