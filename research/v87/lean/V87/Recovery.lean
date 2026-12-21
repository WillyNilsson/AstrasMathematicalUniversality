import V87.ReesDepth

/-!
Large-depth recovery on the entire metric closure of finite-height
points. This is the distance conclusion of the comparison. Convergence
of displacement distributions needs more information.
-/

open CatZeroCone Filter Topology NumberField IsDedekindDomain FiltrationCone Finset
open scoped NNReal RealInnerProductSpace

namespace V87
noncomputable section

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L}
  {x y : X} {A B C : ℝ}


def finiteLocus (X : FiltrationCone L) : Set X := {x | ∃ c, (filtration X).Cap x c}

variable (P : HeightOneSpectrum (𝓞 L))

theorem recover_finite (hx : (filtration X).Cap x A) (hy : (filtration X).Cap y B) :
    Tendsto (fun s : ℝ≥0 => observed P.pairing (s • x) (s • y) / (s : ℝ))
      atTop (𝓝 (dist x y)) := by
  let a (s : ℝ≥0) := observed P.pairing (s • x) (s • y) / (s : ℝ)
  have grow : Tendsto (fun s : ℝ≥0 => P.normalizedLogNorm * (s : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop P.normalizedLogNorm_pos NNReal.map_coe_atTop.le
  have vanish : Tendsto (fun s => (dist x y - a s)^2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' ((tendsto_const_nhds (x := 4 * (A+B-0))).div_atTop grow)
      (.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with s h
    exact (le_div_iff₀' (mul_pos P.normalizedLogNorm_pos (NNReal.coe_pos.mpr h))).mpr
      (one_depth P hx hy cap_zero_floor s (NNReal.coe_pos.mpr h))
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.dist_eq, abs_sub_comm (a _), Real.sqrt_sq_eq_abs, Real.sqrt_zero, a]
    using vanish.sqrt

private theorem close_bound (B : BusemannPairing X 1) (x y u v : X) (s : ℝ≥0)
    (hs : 0 < (s : ℝ)) :
    observed B (s • u) (s • v) / (s : ℝ) ≤
    dist x u + observed B (s • x) (s • y) / (s : ℝ) + dist y v := by
  have h := compatible_observed B
  have step := h.triangle (s • u) (s • x) (s • v)
  have endp := h.triangle (s • x) (s • y) (s • v)
  have a := h.le (s • u) (s • x)
  have b := h.le (s • y) (s • v)
  rw [dist_smul_smul, dist_comm u] at a
  rw [dist_smul_smul] at b
  field_simp
  linarith only [step, endp, a, b]

theorem recover_observed (hx : x ∈ closure (finiteLocus X))
    (hy : y ∈ closure (finiteLocus X)) :
    Tendsto (fun s : ℝ≥0 => observed P.pairing (s • x) (s • y) / (s : ℝ))
      atTop (𝓝 (dist x y)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have tiny : 0 < ε / 5 := by positivity
  obtain ⟨u, ⟨a, au⟩, xu⟩ := Metric.mem_closure_iff.mp hx (ε/5) tiny
  obtain ⟨v, ⟨b, bv⟩, yv⟩ := Metric.mem_closure_iff.mp hy (ε/5) tiny
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0), Metric.tendsto_nhds.mp
    (recover_finite P au bv) (ε/5) tiny] with s h small
  have hs := NNReal.coe_pos.mpr h
  obtain ⟨l,r⟩ := normalized_bounds (x := x) (y := y) P s hs
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (l.trans r))]
  rw [Real.dist_eq, abs_lt] at small
  have yb := dist_triangle u v y
  rw [dist_comm v y] at yb
  linarith only [small.1, xu, yv, dist_triangle x u y, yb, close_bound P.pairing x y u v s hs]

theorem recover_rees (hx : x ∈ closure (finiteLocus X)) (hy : y ∈ closure (finiteLocus X)) :
    Tendsto (fun s : ℝ≥0 => reesDistance P (s • x) (s • y) / (s : ℝ))
      atTop (𝓝 (dist x y)) := by
  refine (recover_observed P hx hy).squeeze' tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with s h
  · exact (normalized_bounds P s (NNReal.coe_pos.mpr h)).1
  · exact (normalized_bounds P s (NNReal.coe_pos.mpr h)).2

end
end V87
