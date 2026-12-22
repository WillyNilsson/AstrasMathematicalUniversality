import V88.GapSoft
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! No finite-support assumption for the law. -/
namespace V88.Gap
open MeasureTheory Filter
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

theorem jensen (hx : Integrable X μ) (hs : Integrable (fun w => soft (X w)) μ) :
    soft (∫ w, X w ∂μ) ≤ ∫ w, soft (X w) ∂μ ∧
    ((∫ w, soft (X w) ∂μ) = soft (∫ w, X w ∂μ) ↔
      X =ᵐ[μ] fun _ => ∫ w, X w ∂μ) := by
  let m := ∫ w, X w ∂μ
  let l := fun w => soft m + slope m*(X w-m)
  have hc : Integrable (fun w => X w-m) μ := hx.sub (integrable_const m)
  have hi : Integrable l μ := (integrable_const _).add (hc.const_mul _)
  have ave : (∫ w, l w ∂μ) = soft m := by
    unfold l
    rw [integral_add (integrable_const _) (hc.const_mul _),integral_const_mul,
        integral_sub hx (integrable_const _)]
    simp [m]
  have low : l ≤ᵐ[μ] fun w => soft (X w) :=
    Eventually.of_forall (fun w => tangent (X w) m)
  have h := integral_mono_ae hi hs low
  rw [ave] at h
  refine ⟨h,?_,?_⟩
  · intro eq
    have nonneg : 0 ≤ᵐ[μ] (fun w => soft (X w)-l w) :=
      low.mono (fun _ hw => sub_nonneg.mpr hw)
    have z := (integral_eq_zero_iff_of_nonneg_ae nonneg (hs.sub hi)).mp
      (by rw [integral_sub hs hi,ave,eq]; exact sub_self _)
    filter_upwards [z] with w hw
    by_contra ne
    have q : soft (X w)-l w = 0 := hw
    exact (strict (show X w ≠ m from ne)).ne (sub_eq_zero.mp q).symm
  · intro eq
    have a : (fun w => soft (X w)) =ᵐ[μ] (fun _ => soft m) :=
      eq.mono (fun _ e => congrArg soft e)
    rw [integral_congr_ae a]
    simp [m]

end
end V88.Gap
