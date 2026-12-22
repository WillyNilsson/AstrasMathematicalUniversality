import V88.TraceTilt

/-! The leading change under a fixed blockwise scalar shift.
No speed of convergence of the original blocks is needed. -/
namespace V88.TraceLoss
open Finset Filter Real Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι] {x : ℝ → ι → ℝ} {a : ι → ℝ}

theorem tilted (lim : ∀ i, Tendsto (fun r => x r i) atTop (𝓝 (a i))) (d : ι → ℝ) :
    Tendsto (fun r => ∑ i, prob (x r) i * d i) atTop (𝓝 (∑ i, prob a i * d i)) := by
  have tm : Tendsto (fun r => ∑ i, exp (x r i)) atTop (𝓝 (∑ i, exp (a i))) :=
    tendsto_finsetSum _ fun i _ => (lim i).rexp
  have tl : Tendsto (fun r => total (x r)) atTop (𝓝 (total a)) :=
    tm.log (mass_pos a).ne'
  exact tendsto_finsetSum _ fun i _ => ((lim i).sub tl).rexp.mul_const (d i)

theorem change (lim : ∀ i, Tendsto (fun r => x r i) atTop (𝓝 (a i))) (d : ι → ℝ) :
    Tendsto (fun r => r*(total (x r)-total (shift (x r) d r))) atTop
      (𝓝 (∑ i, prob a i * d i)) := by
  have l : ∀ i, Tendsto (fun r => shift (x r) d r i) atTop (𝓝 (a i)) := by
    intro i
    have q : Tendsto (fun r : ℝ => d i / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [shift,sub_zero] using (lim i).sub q
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tilted (x := fun r => shift (x r) d r) l d) (tilted lim d)
    ((eventually_gt_atTop 0).mono fun r hr => (bracket (x r) d hr).1)
    ((eventually_gt_atTop 0).mono fun r hr => (bracket (x r) d hr).2)

end
end V88.TraceLoss
