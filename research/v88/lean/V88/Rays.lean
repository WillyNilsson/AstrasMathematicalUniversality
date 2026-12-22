import V88.Escape
import Mathlib.Analysis.InnerProductSpace.Basic

/-! The limiting movement to two distant sites in an arbitrary direction. -/

noncomputable section

open Filter Topology
open scoped RealInnerProductSpace

namespace V88.Fusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem ray {v : E} (hv : ‖v‖ = 1) (x : E) :
    Tendsto (fun r : ℝ => ‖r • v - x‖ - r) atTop (𝓝 (-⟪v,x⟫)) := by
  let z := ⟪v,x⟫
  let D := fun r : ℝ => ‖r • v - x‖ + (r-z)
  have ht : Tendsto D atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _ (-z)
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
    exact Eventually.of_forall fun r => by
      change -z+r ≤ ‖r • v - x‖ + (r-z)
      linarith [norm_nonneg (r • v - x)]
  have he := (ht.const_div_atTop (‖x‖^2-z^2)).sub_const z
  rw [zero_sub] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_gt_atTop 0)] with r hr hp
  have hn := norm_sub_sq_real (r • v) x
  rw [real_inner_smul_left, norm_smul_of_nonneg hr.le, hv, mul_one] at hn
  change (‖x‖^2-z^2) / D r - z = ‖r • v - x‖ - r
  apply sub_eq_iff_eq_add.mpr
  rw [div_eq_iff hp.ne']
  unfold D z
  linarith

def transit (v x y : E) (r : ℝ) :=
  ‖r • v - x‖ + ‖r • (-v) - y‖ - 2*r

theorem transit_limit {v : E} (hv : ‖v‖ = 1) (x y : E) :
    Tendsto (transit v x y) atTop (𝓝 (-⟪v,x-y⟫)) := by
  have he := (ray hv x).add (ray (v := -v) (by rwa [norm_neg]) y)
  rw [inner_neg_left] at he
  rw [inner_sub_right, show - (⟪v,x⟫ - ⟪v,y⟫) = -⟪v,x⟫ + -(-⟪v,y⟫) by ring]
  exact he.congr' (Eventually.of_forall fun r => by unfold transit; ring)

theorem overhead_limit {v : E} (hv : ‖v‖ = 1) (x : E) :
    Tendsto (transit v x x) atTop (𝓝 0) := by
  simpa using transit_limit hv x x

/-- Recover the norm of the optimizing vector without any required
rotational symmetry of the score. -/
theorem optimize (e : E) (he : ‖e‖ = 1) (X Y : E) (a c : ℝ)
    (test : ∀ v : E, ‖v‖ = 1 → a*‖X‖ + (1-a)*⟪v,X⟫ + ⟪v,Y⟫ ≤ c) :
    a*‖X‖ + ‖(1-a) • X + Y‖ ≤ c := by
  let z := (1-a) • X + Y
  have hi (v : E) (hv : ‖v‖ = 1) : a*‖X‖ + ⟪v,z⟫ ≤ c := by
    unfold z
    rw [inner_add_right, real_inner_smul_right, ← add_assoc]
    exact test _ hv
  change a*‖X‖ + ‖z‖ ≤ c
  by_cases hz : z = 0
  · simpa [hz] using hi e he
  have hp := norm_pos_iff.mpr hz
  have hv : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  have hh := hi _ hv
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
    sq, ← mul_assoc, inv_mul_cancel₀ hp.ne',one_mul] at hh
  exact hh

end V88.Fusion
