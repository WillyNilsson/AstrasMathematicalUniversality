import V88.WireStrip

/-! Reroute the long wire and sum the exact squared transverse offsets. -/
namespace V88.Shift
open Finset
noncomputable section

theorem bend {b : ℝ} (hb : 0 < b) (y : ℝ) :
    2 * Real.sqrt (b^2+y^2) ≤ 2*b + y^2/b := by
  have h := sq_nonneg (Real.sqrt (b^2+y^2)-b)
  rw [sub_sq,Real.sq_sqrt (by positivity)] at h
  rw [← sub_le_iff_le_add',le_div_iff₀ hb]
  linarith

theorem centers_sq (r : ℝ) (m : ℕ) :
    (∑ i ∈ range m, (center r m i)^2) = r^2*m*((m:ℝ)^2-1)/3 := by
  let f (i : ℕ) := ((2*i-(m:ℝ))^3-2*i)*r^2/6
  have he (i : ℕ) : (center r m i)^2 = f (i+1)-f i := by
    simp only [f,center,Nat.cast_succ]
    ring
  simp only [he]
  rw [sum_range_sub]
  simp only [f,Nat.cast_zero]
  ring

variable {d : Cost} {s : ℝ}

theorem Cap.bend (h : Cap d s) {t R : ℝ} (hR : t < R) (y : ℝ) :
    lossX d s t 0 y ≤ lossX d s R 0 0 + s * (y^2/(R-t)) := by
  have a := h.tri (-R,0) (-t,y) (R,0)
  have b := h.tri (-t,y) (t,y) (R,0)
  have c := h.upper (-R,0) (-t,y)
  have e := h.upper (t,y) (R,0)
  change d (-R,0) (-t,y) ≤ s * Real.sqrt ((-R- -t)^2+(0-y)^2) at c
  change d (t,y) (R,0) ≤ s * Real.sqrt ((t-R)^2+(y-0)^2) at e
  rw [zero_sub,neg_sq,show (-R- -t)^2=(R-t)^2 by ring] at c
  rw [sub_zero,show (t-R)^2=(R-t)^2 by ring] at e
  have f := mul_le_mul_of_nonneg_left (Shift.bend (sub_pos.mpr hR) y) h.mass
  simp only [lossX,zero_sub,zero_add]
  linarith only [a,b,c,e,f]

theorem Cap.rows (h : Cap d s) {r R : ℝ} {m : ℕ} (hR : m*r < R) :
    (∑ j ∈ range m, ∑ i ∈ range m, lossX d s r (center r m i) (center r m j)) ≤
      m * (lossX d s R 0 0 + s*r^2*((m:ℝ)^2-1)/(3*(R-m*r))) := by
  refine le_trans (sum_le_sum (s := range m) fun j _ =>
    (h.strip r (center r m j) m).trans (h.bend hR _)) ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,centers_sq]
  exact le_of_eq (by rw [mul_inv_rev]; ring)

end
end V88.Shift
