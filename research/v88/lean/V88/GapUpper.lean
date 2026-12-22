import V88.GapSoft

/-! The opposite sign for an upper envelope. Variables x and y are
the two relative exponential readings of the same sample. -/
namespace V88.Gap
open Real

theorem upper {a b x y s u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a+b = 1)
    (hx : x ≤ 1) (hy : y ≤ 1) (hu : x*y ≤ u) (hs : s ≤ a*x+b*y) :
    min a b * (1-u) ≤ 1-s := by
  have h := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have he : 1-u ≤ 1-x+(1-y) := by linarith
  have h₀ := mul_le_mul_of_nonneg_left he (le_min ha hb)
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left a b) (sub_nonneg.mpr hx)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right a b) (sub_nonneg.mpr hy)
  linarith

theorem strict_upper {a b x y s u : ℝ} (ha : 0 < a) (hb : 0 < b) (ab : a+b = 1)
    (hx : x ≤ 1) (hy : y ≤ 1) (hu : x*y ≤ u) (hs : s ≤ a*x+b*y)
    (lt : u < 1) : s < 1 := by
  have p := mul_pos (lt_min ha hb) (sub_pos.mpr lt)
  exact sub_pos.mp (p.trans_le (upper ha.le hb.le ab hx hy hu hs))

theorem lower {x y s u : ℝ} (h : x*y = u) (lo : 0 ≤ x+y) (hs : x+y ≤ 2*s) :
    u ≤ s^2 := by
  nlinarith [sq_nonneg (x-y)]

theorem pair_bounds {x y X Y s u : ℝ}
    (hx : x ≤ 1) (hy : y ≤ 1) (hu : x*y ≤ u) (hs : 2*s ≤ x+y)
    (h : X*Y = u) (lo : 0 ≤ X+Y) (high : X+Y ≤ 2*s) :
    2*s-1 ≤ u ∧ u ≤ s^2 := by
  exact ⟨by linarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)],
    lower h lo high⟩

theorem small_error {s u : ℝ} (h : 2*s-1 ≤ u ∧ u ≤ s^2) :
    0 ≤ 2*(1-s)-(1-u) ∧ 2*(1-s)-(1-u) ≤ (1-s)^2 := by
  constructor <;> linarith

end V88.Gap
