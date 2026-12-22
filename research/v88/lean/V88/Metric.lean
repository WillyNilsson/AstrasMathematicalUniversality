import V88.Rigidity

/-!
The AAC curvature limit determines the entire wire norm. For each fixed x,
the squared residual along the vertical line has the midpoint property
and a finite limit at positive infinity. It must be constant.
-/

open Tensor Real Filter Topology

noncomputable section

namespace V88.Rigid

variable {K : Type} [ValuedSeminormedRing K] (F : GeodesicFunctional K) [F.IsCurved]

theorem residual (x : ℝ) :
    Tendsto (fun z : ℝ => F.norm (x,z)^2 - z^2) atTop (𝓝 (2*x^2)) := by
  have h := GeodesicFunctional.IsCurved.tendsto_mul_norm_sub (F := F) x
  have h0 : Tendsto (fun z : ℝ => F.norm (x,z)-z) atTop (𝓝 0) := by
    refine (h.div_atTop tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    change z * (F.norm (x,z) - z) / z = _
    field_simp
  have h1 := (h.const_mul 2).add (h0.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0), add_zero] at h1
  refine h1.congr' (Eventually.of_forall fun z => ?_)
  dsimp
  ring

theorem norm_sq (x y : ℝ) : F.norm (x,y)^2 = 2*x^2 + y^2 := by
  let R (t : ℝ) := F.norm (x,t)^2 - t^2
  have limit : Tendsto R atTop (𝓝 (2*x^2)) := residual F x
  have h : Tendsto (fun t : ℝ => y+t) atTop atTop :=
    tendsto_atTop_add_const_left _ y tendsto_id
  have h' := ((limit.comp h).const_mul 2).sub (limit.comp (h.atTop_add_atTop tendsto_id))
  have con : Tendsto (fun _ : ℝ => R y) atTop (𝓝 (2*(2*x^2) - 2*x^2)) := by
    refine h'.congr' (Eventually.of_forall fun t => ?_)
    change 2*R (y+t) - R (y+t+t) = R y
    have e := parallelogram F (x,y+t) (0,t)
    rw [show (x,y+t) + (0,t) = ((x,y+t+t) : Plane) by ext <;> simp,
      show (x,y+t) - (0,t) = ((x,y) : Plane) by ext <;> simp, F.norm_zero_mk, sq_abs] at e
    unfold R
    linarith
  have eq := tendsto_nhds_unique con (tendsto_const_nhds (x := R y))
  unfold R at eq
  linarith

theorem wire (p q : Plane) : F.dist p q =
    √(2 * (q.1 - p.1)^2 + (q.2 - p.2)^2) := by
  rw [F.dist_eq_norm_sub, ← norm_sq F, sqrt_sq (apply_nonneg F.norm _)]
  rfl

end V88.Rigid
