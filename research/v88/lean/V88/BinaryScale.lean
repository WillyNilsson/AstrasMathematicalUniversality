import V88.BinarySlope

/-! The baseline is one-sided at every finite index. -/
namespace V88.Binary
open Real
noncomputable section

def scale (n : ℕ) : ℝ := 1+2*n
def theta (b h c H L : ℝ) (n : ℕ) := scale n / denom b h c (H-L)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem denom_mono {b : ℝ} (hb : 0 < b) (h c : ℝ) {x y : ℝ}
    (le : x ≤ y) : denom b h c y ≤ denom b h c x := by
  unfold denom
  gcongr

theorem large {b h c H : ℝ} {n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (hc : H+b*log n ≤ h+c) : scale n ≤ denom b h c H := by
  have t := exp_le_exp.mpr (show log n ≤ (h+c-H)/b by
    rw [le_div_iff₀ hb]; linarith)
  rw [exp_log (by positivity)] at t
  unfold denom scale
  linarith

theorem increasing {b : ℝ} (hb : 0 < b) (h c : ℝ) {x y : ℝ}
    (le : x ≤ y) : response b h c x ≤ response b h c y :=
  sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr le) (denom_pos _ _ _ _).le).trans
    (support hb h c x y))

theorem below {b h c H x : ℝ} {n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (hc : H+b*log n ≤ h+c) (hx : 0 ≤ x) :
    scale n*(response b h c H-response b h c (H-x)) ≤ x := by
  have f := support hb h c H (H-x)
  rw [show H-x-H = -x by ring,neg_div] at f
  have p := mul_le_mul_of_nonneg_left (show response b h c H-response b h c (H-x) ≤
        x/denom b h c H by linarith) (scale_pos n).le
  apply p.trans
  rw [← mul_div_assoc,div_le_iff₀ (denom_pos _ _ _ _),mul_comm]
  exact mul_le_mul_of_nonneg_left (large hb hn hc) hx

theorem above {b h c H x L : ℝ} {n : ℕ} (hb : 0 < b) (hx : 0 ≤ x) (hl : 0 ≤ L) :
    theta b h c H L n * min x L ≤
    scale n*(response b h c H-response b h c (H-x)) := by
  let y := min x L
  have y0 : 0 ≤ y := le_min hx hl
  have e := support hb h c (H-y) H
  rw [show H-(H-y) = y by ring] at e
  have v := div_le_div_of_nonneg_left y0 (denom_pos b h c (H-y))
    (denom_mono hb h c (show H-L ≤ H-y from sub_le_sub_left (min_le_right x L) _))
  have p := increasing hb h c (show H-x ≤ H-y from sub_le_sub_left (min_le_left x L) _)
  rw [theta,div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (scale_pos _).le
  exact v.trans (e.trans (sub_le_sub_left p _))

end
end V88.Binary
