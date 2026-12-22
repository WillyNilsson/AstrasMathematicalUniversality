import V88.GapLaw

/-! The maximum of the centered absolute-deviation curve determines
the missing mean. The bound also controls errors in the recovered mean. -/
namespace V88.Gap
open MeasureTheory Filter
noncomputable section

theorem chord {x a d : ℝ} (hx : |x| ≤ d) (ha : |a| ≤ d) :
    d*|x+a| ≤ d*|a|+(d-|a|)*|x|+a*x := by
  have H := mul_nonneg (sub_nonneg.mpr hx) (abs_nonneg a)
  have G := mul_nonneg (sub_nonneg.mpr ha) (abs_nonneg x)
  have d0 := (abs_nonneg a).trans ha
  have xx := mul_nonneg d0 (abs_nonneg x)
  have aa := mul_nonneg d0 (abs_nonneg a)
  have b := mul_nonneg d0 (abs_nonneg (x+a))
  rcases abs_choice x with h|h <;> rcases abs_choice a with g|g <;>
    rcases abs_choice (x+a) with e|e <;> simp only [h,g,e] at * <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

def curve (μ : Measure Ω) (X : Ω → ℝ) (s : ℝ) :=
  ((∫ w, |X w-s| ∂μ) - |(∫ w, X w ∂μ)-s|)/2

theorem height (μ : Measure Ω) (X : Ω → ℝ) :
    curve μ X (∫ w, X w ∂μ) = (∫ w, |X w-(∫ v, X v ∂μ)| ∂μ)/2 := by
  simp [curve]

theorem peak (hi : Integrable X μ) {d m t : ℝ} (hm : (∫ w, X w ∂μ) = m)
    (hx : ∀ᵐ w ∂μ, |X w-m| ≤ d) (ht : |m-t| ≤ d) :
    d*curve μ X t ≤ (d-|m-t|)*curve μ X m := by
  have a : Integrable (fun w => X w-m) μ := hi.sub (integrable_const m)
  have b : Integrable (fun w => X w-t) μ := hi.sub (integrable_const t)
  have c := a.abs.const_mul (d-|m-t|)
  have g : (fun w => d*|X w-t|) ≤ᵐ[μ]
      fun w => (d*|m-t|+(d-|m-t|)*|X w-m|)+(m-t)*(X w-m) := by
    filter_upwards [hx] with w hw
    simpa [sub_add_sub_cancel] using chord hw ht
  have k := integral_mono_ae (b.abs.const_mul d)
    (((integrable_const _).add c).add (a.const_mul _)) g
  simp only [Pi.add_apply] at k
  rw [integral_add (show Integrable (fun x => d*|m-t|+(d-|m-t|)*|X x-m|) μ from
        (integrable_const _).add c) (a.const_mul _),
      integral_add (integrable_const _) c,integral_const_mul,integral_const_mul,
      integral_const_mul,integral_const_mul,integral_sub hi (integrable_const _),hm] at k
  simp only [integral_const,probReal_univ,one_smul,sub_self,mul_zero,add_zero] at k
  unfold curve
  rw [hm,sub_self,abs_zero]
  linarith

theorem locate {d m t u v e : ℝ} (hd : 0 ≤ d)
    (h : d*v ≤ (d-|m-t|)*u) (close : u-v ≤ 2*e) : |m-t| * u ≤ 2*d*e := by
  linarith [mul_le_mul_of_nonneg_left close hd]

end
end V88.Gap
