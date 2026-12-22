import V88.WireCompact

/-! A microscopic loss proportional to radius passes to every fixed
radius. There is no rounding cost after taking arbitrarily small cells. -/
namespace V88.Shift
open Filter Topology
noncomputable section

variable {d : Cost} {s : ℝ}

theorem Cap.small (h : Cap d s) {R x : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hx : 0 < x)
    (tests : ∀ b : ℝ, 0 < b → ∃ r : ℝ, 0 < r ∧ r < b ∧ ∀ a, x*r ≤ loss d s r a) :
    Shift.gap s x * R ≤ loss d s R (0,0) := by
  by_contra! e
  obtain ⟨r,p,u,l⟩ := tests ((Shift.gap s x*R-loss d s R (0,0))/x)
    (div_pos (sub_pos.mpr e) hx)
  have f := h.gap hs p hR (mul_pos hx p) l
  rw [mul_div_cancel_right₀ _ p.ne'] at f
  linarith only [f,(lt_div_iff₀ hx).mp u]

theorem Cap.small_limit (h : Cap d s) {R x : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hx : 0 < x)
    (tests : ∀ y : ℝ, 0 < y → y < x → ∀ b : ℝ, 0 < b →
      ∃ r : ℝ, 0 < r ∧ r < b ∧ ∀ a, y*r ≤ loss d s r a) :
    Shift.gap s x * R ≤ loss d s R (0,0) := by
  have hc : Continuous (fun t => Shift.gap s t * R) := by
    unfold Shift.gap
    fun_prop
  refine le_of_tendsto
    (hc.continuousWithinAt (x := x) (s := Set.Iio x)).tendsto ?_
  filter_upwards [Ioo_mem_nhdsLT hx] with y hy
  exact h.small hs hR hy.1 (tests y hy.1 hy.2)

theorem inverse {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (h : gap 1 x ≤ z) :
    x ≤ z + 2 * Real.sqrt (2*z/3) := by
  let a := Real.sqrt (1 + 3*x/(2*1))
  have f : a^2 = 1+3*x/(2*1) := Real.sq_sqrt (by positivity)
  change 2*1/3*(a-1)^2 ≤ z at h
  have e : 2/3*(a-1) ≤ Real.sqrt (2*z/3) := by
    have q := Real.sqrt_nonneg (2*z/3)
    have t := Real.sq_sqrt (show 0 ≤ 2*z/3 by positivity)
    nlinarith only [h,t,q]
  linarith only [f,h,e]

end
end V88.Shift
