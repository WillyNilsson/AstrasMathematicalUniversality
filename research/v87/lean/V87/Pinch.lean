import V87.Transfer

/-!
A weighted upper bound using the joint observation and any common observation.
The same proof in a CAT(0) space uses two points on the two comparison segments.
-/

open Function Discrete ModP CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace V87

variable {α β γ : Type} {F : SampleSpace → α} {G : SampleSpace → β} {W : SampleSpace → γ}
variable {X : Type*} [CatZeroCone X]

/-- A weighted four-point inequality. The weights on each pair may be arbitrary. -/
private theorem four_weights (x y j w : X) (a b u v : ℝ≥0) :
    2 * (a * u * ⟪x, j⟫ + a * v * ⟪x, w⟫ + (b * u * ⟪y, j⟫ + b * v * ⟪y, w⟫)) ≤
    ((a : ℝ) * ‖x‖) ^ 2 + ((b : ℝ) * ‖y‖) ^ 2 + 2 * (a * b * ⟪x, y⟫) +
    (((u : ℝ) * ‖j‖) ^ 2 + ((v : ℝ) * ‖w‖) ^ 2 + 2 * (u * v * ⟪j, w⟫)) := by
  have le := (mul_le_mul_of_nonneg_left
    (le_inner_coneAdd_coneAdd (a • x) (b • y) (u • j) (v • w)) (show (0 : ℝ) ≤ 2 by norm_num)).trans
    (two_mul_inner_le ..)
  simpa only [inner_smul_smul, norm_coneAdd_sq, CatZeroCone.norm_smul] using le

variable (X) [EntropyCone X]

/-- Comparable observations have exactly the entropy of the smaller as pairing. -/
theorem inner_refinement (hf : DependsOnFinite F) (h : G.FactorsThrough F) :
    ⟪info X F, info X G⟫ = entropy G := by
  rw [inner_def, refinement X hf h, norm_info_sq hf, norm_info_sq (hf.of_factorsThrough h)]
  ring

/-- Write t for the remaining joint entropy, and p for the weighted sum of
the remaining marginal entropies. Then t·a·b·d² ≤ p((a+b)t − p). -/
theorem weighted (hf : DependsOnFinite F) (hg : DependsOnFinite G)
    (wf : W.FactorsThrough F) (wg : W.FactorsThrough G) (a b : ℝ≥0) :
    let t := entropy (pair F G) - entropy W
    let p := (a : ℝ) * (entropy F - entropy W) + (b : ℝ) * (entropy G - entropy W)
    t * a * b * dist (info X F) (info X G) ^ 2 ≤ p * (((a : ℝ) + b) * t - p) := by
  intro t p
  let J := pair F G
  have hj := hf.prodMk hg
  have fj := factorsThrough_pair_left F G
  have gj := factorsThrough_pair_right F G
  have wj : W.FactorsThrough J := fun _ _ eq => wf (fj eq)
  have f0 := sub_nonneg.mpr (entropy_le_of_factorsThrough hf wf)
  have g0 := sub_nonneg.mpr (entropy_le_of_factorsThrough hg wg)
  have ft : entropy F - entropy W ≤ t := sub_le_sub (entropy_le_of_factorsThrough hj fj) le_rfl
  have gt : entropy G - entropy W ≤ t := sub_le_sub (entropy_le_of_factorsThrough hj gj) le_rfl
  have t0 : 0 ≤ t := f0.trans ft
  have p0 : 0 ≤ p := add_nonneg (mul_nonneg a.coe_nonneg f0) (mul_nonneg b.coe_nonneg g0)
  have pt : p ≤ ((a : ℝ) + b) * t := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ft a.coe_nonneg)
      (mul_le_mul_of_nonneg_left gt b.coe_nonneg)
  rcases t0.eq_or_lt with z | pos
  · rw [← z, zero_mul, zero_mul, zero_mul]
    exact mul_nonneg p0 (sub_nonneg.mpr (z ▸ pt))
  let A : ℝ≥0 := ⟨t * a, mul_nonneg t0 a.coe_nonneg⟩
  let B : ℝ≥0 := ⟨t * b, mul_nonneg t0 b.coe_nonneg⟩
  let U : ℝ≥0 := ⟨p, p0⟩
  let V : ℝ≥0 := ⟨((a : ℝ) + b) * t - p, sub_nonneg.mpr pt⟩
  have le := four_weights (info X F) (info X G) (info X J) (info X W) A B U V
  simp only [inner_comm (info X F) (info X J), inner_comm (info X G) (info X J),
    inner_refinement X hj fj, inner_refinement X hj gj, inner_refinement X hf wf,
    inner_refinement X hg wg, inner_refinement X hj wj, mul_pow, norm_info_sq hf,
    norm_info_sq hg, norm_info_sq hj, norm_info_sq (hf.of_factorsThrough wf),
    show (A : ℝ) = t * a from rfl, show (B : ℝ) = t * b from rfl, show (U : ℝ) = p from rfl,
    show (V : ℝ) = ((a : ℝ) + b) * t - p from rfl, J] at le
  apply le_of_mul_le_mul_left _ pos
  rw [dist_sq_eq, norm_info_sq hf, norm_info_sq hg]
  unfold p t at *
  linarith only [le]

/-- Let t be the remaining joint entropy and m the remaining mutual
information. The ordinary upper bound t improves by m²/t when t is positive. -/
theorem pinch (hf : DependsOnFinite F) (hg : DependsOnFinite G)
    (wf : W.FactorsThrough F) (wg : W.FactorsThrough G) :
    let t := entropy (pair F G) - entropy W
    let m := entropy F + entropy G - entropy (pair F G) - entropy W
    t * dist (info X F) (info X G) ^ 2 + m ^ 2 ≤ t ^ 2 := by
  intro t m
  have le := weighted X hf hg wf wg 1 1
  simp only [NNReal.coe_one, mul_one, one_mul] at le
  unfold t m
  linarith

end V87
