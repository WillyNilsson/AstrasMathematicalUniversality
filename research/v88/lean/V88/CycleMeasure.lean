import V88.CycleDensity
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Recover the law from just the means of the original observations. -/
namespace V88.Cycle
open MeasureTheory Set Topology Filter

noncomputable section
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem finite (f : C(X,ℝ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem expected : Continuous (fun f : C(X,ℝ) => ∫ x, f x ∂μ) := by
  refine LipschitzWith.continuous (K := 1) (lipschitzWith_iff_dist_le_mul.mpr ?_)
  intro f g
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  rw [← integral_sub (finite μ f) (finite μ g)]
  have k := norm_integral_le_of_norm_le_const
    (μ := μ) (f := fun x => f x-g x) (C := ‖f-g‖)
    (Eventually.of_forall fun x => (f-g).norm_coe_le_norm x)
  simpa only [probReal_univ,mul_one] using k

theorem measure [T2Space X] [μ.Regular] [ν.Regular]
    (E : AddSubmonoid C(X,ℝ)) (m : softMax E) {c : ℝ} (hc : c ≠ 0)
    (one : ContinuousMap.const X c ∈ E)
    (sep : ∀ x y : X, x ≠ y → ∃ a ∈ E, a x ≠ a y)
    (same : ∀ a ∈ E, ∫ x, a x ∂μ = ∫ x, a x ∂ν) : μ = ν := by
  let S := {f : C(X,ℝ) | ∫ x, f x ∂μ = ∫ x, f x ∂ν}
  have closed : IsClosed S := isClosed_eq (expected μ) (expected ν)
  have incl : (ratios E : Set C(X,ℝ)) ⊆ S := by
    rintro f ⟨n,hn,a,ha,b,hb,h⟩
    have eq : (fun x => (n:ℝ)*f x) = fun x => a x-b x := funext h
    change ∫ x, f x ∂μ = ∫ x, f x ∂ν
    apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
    rw [← integral_const_mul,← integral_const_mul,eq,
      integral_sub (finite μ a) (finite μ b),integral_sub (finite ν a) (finite ν b),
      same a ha,same b hb]
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact closure_minimal incl closed (dense E m hc one sep f.toContinuousMap)

end
end V88.Cycle
