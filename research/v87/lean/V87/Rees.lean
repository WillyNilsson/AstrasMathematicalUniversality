import V87.RayPairing
import V87.Transfer

/-!
The local terms in abc-lean are obtained from Rees filtrations in
successive quotients, with a second rescaling by k!. Here we read
each finite term as the negative Busemann value of an actual ray in
OpenAI's CAT.Space API. Moving the origin need not preserve distances
between points on distinct rays.
-/

open CatZeroCone
open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped NNReal RealInnerProductSpace

namespace V87

variable {X Y : Type*} [CatZeroCone X] [CatZeroCone Y] {f : X → Y}

private theorem move_short (hf : IsNormPreservingContraction f) (o : Y)
    (x y : X) (s t : ℝ≥0) :
    dist (o ∔ s • f x) (o ∔ t • f y) ≤ dist (s • x) (t • y) := by
  rw [coneAdd_comm o, coneAdd_comm o]
  refine (dist_coneAdd_right_le ..).trans ?_
  rw [← hf.map_smul, ← hf.map_smul]
  exact hf.dist_le ..

/-- A ray starts at the adic filtration o and proceeds in the
direction of f x. The norm is the original generic speed. -/
noncomputable def movedRay (hf : IsNormPreservingContraction f) (o : Y) (x : X) :
    Ray Y where
  path s := o ∔ s • f x
  speed := ‖x‖
  dist_eq s t := by
    refine le_antisymm ((move_short hf o x x s t).trans_eq ?_) ?_
    · have h := CatZeroCone.norm_nonneg x
      rw [← sq_eq_sq₀ dist_nonneg (by positivity), NNReal.dist_eq, dist_sq_eq, inner_smul_smul,
        inner_self, CatZeroCone.norm_smul, CatZeroCone.norm_smul, mul_pow |(s : ℝ) - t|, sq_abs]
      ring
    · have h := abs_dist_sub_le (o ∔ s • f x) (o ∔ t • f x) o
      rw [dist_comm _ o, dist_comm (o ∔ t • f x) o, dist_self_coneAdd, dist_self_coneAdd,
        CatZeroCone.norm_smul, CatZeroCone.norm_smul, hf.map_norm, ← sub_mul, abs_mul,
        abs_of_nonneg (CatZeroCone.norm_nonneg x)] at h
      rw [NNReal.dist_eq]
      exact h

theorem movedRay_specializes (hf : IsNormPreservingContraction f) (o : Y) :
    Specializes (movedRay hf o) where
  speed _ := rfl
  short := move_short hf o

/-- An exact translation between Busemann signs. It holds in the
finite local cone, before taking either limit. -/
theorem movedRay_bus (hf : IsNormPreservingContraction f) (o : Y) (y : X) (z : Y) :
    (movedRay hf o y).bus z = ⟪f y, o⟫ - ⟪f y, z⟫ := by
  let r := movedRay hf o y
  apply le_antisymm
  · apply sub_nonpos.mp
    suffices r.bus z - (⟪f y, o⟫ - ⟪f y, z⟫) ≤ 0 * dist z o by simpa [r] using this
    refine Real.le_mul_of_forall_two_mul_le_sq_add_sq le_rfl dist_nonneg fun s => ?_
    have h := (r.dist_sq_lower z s).trans (dist_coneAdd_sq_le z o (s • f y))
    rw [CatZeroCone.norm_smul, hf.map_norm, CatZeroCone.inner_smul_left,
      CatZeroCone.inner_smul_left, show r.speed = ‖y‖ from rfl] at h
    linarith only [h]
  · apply ge_of_tendsto' (r.tendsto_bus z)
    intro s
    change _ ≤ ‖y‖ * (dist z (o ∔ s • f y) - (s : ℝ) * ‖y‖)
    have h := inner_add_inner_le (f y) o (s • f y)
    have b := inner_sub_inner_le (f y) (o ∔ s • f y) z
    rw [CatZeroCone.inner_smul_right, inner_self, hf.map_norm] at h
    rw [hf.map_norm, dist_comm] at b
    linarith only [h, b]

/-- Comparison in a single finite geometry. -/
theorem movedRay_bounds (hf : IsNormPreservingContraction f) (o : Y) (x y : X) :
    let D := dist x y ^ 2 - dist (o ∔ f x) (o ∔ f y) ^ 2
    let E := ⟪f y, o ∔ f x⟫ - ⟪f y, o⟫ - ⟪y, x⟫
    2 * E ≤ D ∧ (dist x y - dist (o ∔ f x) (o ∔ f y)) ^ 2 ≤ 2 * E := by
  let _ : Space Y := catSpace Y
  have h := (movedRay_specializes hf o).distance_cost x y
  simp only [movedRay_bus, neg_sub] at h
  simpa only [movedRay, one_smul] using h

end V87
