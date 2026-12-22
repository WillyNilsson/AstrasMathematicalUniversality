import V88.TraceChange

/-! The weight of a block is the total probability of its columns. -/
namespace V88.TraceLoss
open Finset Filter Real Topology
noncomputable section

variable {ι Z : Type*} [Fintype ι] [Fintype Z] [Nonempty Z] [DecidableEq Z]
  {x : ℝ → Z → ℝ} {a : Z → ℝ} {u : ι → ℝ} {φ : ι → Z}

omit [Nonempty Z] in
theorem aggregate (groups : ∀ z, exp (a z) = ∑ i with φ i = z, exp (u i)) (d : Z → ℝ) :
    (∑ z, prob a z * d z) = ∑ i, prob u i * d (φ i) := by
  have t : total a = total u := by
    unfold total
    simp_rw [groups]
    rw [sum_fiberwise]
  rw [← sum_fiberwise univ φ (fun i => prob u i * d (φ i))]
  refine sum_congr rfl fun z _ => ?_
  have h : (∑ i with φ i = z, prob u i * d (φ i)) =
      ∑ i with φ i = z, prob u i * d z := by
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [h,← sum_mul]
  simp only [prob,t,exp_sub,groups,div_eq_mul_inv,← sum_mul]

theorem readout (lim : ∀ z, Tendsto (fun r => x r z) atTop (𝓝 (a z)))
    (groups : ∀ z, exp (a z) = ∑ i with φ i = z, exp (u i)) (d : Z → ℝ) :
    Tendsto (fun r => r*(total (x r)-total (shift (x r) d r))) atTop
      (𝓝 (∑ i, prob u i * d (φ i))) := by
  rw [← aggregate groups]
  exact change lim d

end
end V88.TraceLoss
