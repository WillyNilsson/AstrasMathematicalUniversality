import V88.GapTail

/-! The curve determines an arbitrary bounded nonconstant real
distribution without its mean as input. -/
namespace V88.Gap
open MeasureTheory Set Real Filter Topology
noncomputable section

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem ramp_price (hi : Integrable id μ) (t : ℝ) (n : ℕ) :
    (∫ x, ramp t n x ∂μ) =
      (2*step n)⁻¹*((∫ x, |x-t| ∂μ)-(∫ x, |x-(t+step n)| ∂μ)+step n) := by
  have ab (s : ℝ) : Integrable (fun x => |x-s|) μ :=
    (hi.sub (integrable_const s)).abs
  have k : Integrable (fun x => |x-t|-|x-(t+step n)|) μ :=
    (ab _).sub (ab _)
  unfold ramp
  rw [integral_const_mul,integral_add k (integrable_const _),integral_sub (ab _) (ab _)]
  simp

theorem deviations (hx : Integrable id μ) (hy : Integrable id ν)
    (h : ∀ t : ℝ, (∫ x, |x-t| ∂μ) = ∫ y, |y-t| ∂ν) : μ = ν := by
  have tails (t : ℝ) : μ.real (Ioi t) = ν.real (Ioi t) := by
    refine tendsto_nhds_unique (tail μ t) ((tail ν t).congr' ?_)
    filter_upwards with n
    rw [ramp_price hx,ramp_price hy,h,h (t+step n)]
  apply Measure.ext_of_Iic
  intro t
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
  change μ.real (Iic t) = ν.real (Iic t)
  rw [← compl_Ioi,probReal_compl_eq_one_sub measurableSet_Ioi,
    probReal_compl_eq_one_sub measurableSet_Ioi,tails]

theorem recover (hx : Integrable id μ) (hy : Integrable id ν)
    {m n d : ℝ} (hm : (∫ x, id x ∂μ) = m) (hn : (∫ x, id x ∂ν) = n)
    (bx : ∀ᵐ x ∂μ, |x-m| ≤ d) (by' : ∀ᵐ x ∂ν, |x-n| ≤ d)
    (dist : |m-n| ≤ d) (pos : 0 < curve μ id m)
    (eq : ∀ t, curve μ id t = curve ν id t) : μ = ν := by
  have ax := peak hx hm bx dist
  have ay := peak hy hn by' (by rwa [abs_sub_comm] : |n-m| ≤ d)
  have nn : 0 ≤ curve ν id n := by
    rw [← hn,height]
    positivity
  rw [abs_sub_comm n m,← eq,← eq n] at ay
  rw [← eq] at nn
  have zero : |m-n| = 0 := by
    apply le_antisymm _ (abs_nonneg _)
    by_contra! h
    linarith [mul_pos h pos,mul_nonneg h.le nn]
  have mn := sub_eq_zero.mp (abs_eq_zero.mp zero)
  apply deviations hx hy
  intro t
  have p := eq t
  unfold curve at p
  rw [hm,hn,mn] at p
  simp only [id_eq] at p
  linarith

end
end V88.Gap
