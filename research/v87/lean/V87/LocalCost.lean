import V87.Reduction
import V87.Bounds

/-!
Interval for the generic cone, the arithmetic pairing at one prime and the
ordinary residue metric. The latter two have different definitions.
-/

open Function NumberField IsDedekindDomain Discrete CatZeroCone
  CatZeroCone.Ultralimit ModP Filter ParabolicBundle FiltrationCone
open scoped NNReal RealInnerProductSpace
open Real

namespace V87

variable {α β γ : Type} {F : SampleSpace → α} {G : SampleSpace → β} {W : SampleSpace → γ}

/-- The inner product of the readings and any larger pairing bounded by
mutual information imply the same interval for the residual cost. -/
theorem cone_bounds (X : Type*) [CatZeroCone X] [EntropyCone X]
    (hf : DependsOnFinite F) (hg : DependsOnFinite G) (fw : W.FactorsThrough F)
    (gw : W.FactorsThrough G) {b : ℝ} (low : ⟪info X F, info X G⟫ ≤ b)
    (hi : b ≤ entropy F + entropy G - entropy (pair F G)) :
    Bounds (entropy (pair F G) - entropy F) (entropy G) (entropy (pair F G) - entropy W)
      (entropy F + entropy G - entropy (pair F G) - entropy W) (entropy G - b) := by
  have hj := hf.prodMk hg
  refine ⟨by linarith, ?_, ?_⟩
  · have step := inner_sub_inner_le (info X G) (info X (pair F G)) (info X F)
    rw [inner_comm, inner_comm (info X G) (info X F),
      inner_refinement X hj (factorsThrough_pair_right ..)] at step
    have r : √(entropy G * (entropy (pair F G) - entropy F)) =
        ‖info X G‖ * dist (info X (pair F G)) (info X F) := by
      rw [← refinement X hj (factorsThrough_pair_left F G), ← norm_info_sq (X := X) hg,
        sqrt_mul (sq_nonneg _), sqrt_sq (CatZeroCone.norm_nonneg _), sqrt_sq dist_nonneg]
    rw [r]
    linarith
  · have nonneg := sub_nonneg.mpr (entropy_le_of_factorsThrough hj
      (show W.FactorsThrough (pair F G) from fun _ _ e => fw (congrArg Prod.fst e)))
    have left := mul_le_mul_of_nonneg_left low nonneg
    have bd := pinch X hf hg fw gw
    dsimp only at bd
    rw [dist_sq_eq, norm_info_sq hf, norm_info_sq hg] at bd
    linarith only [left, bd]

theorem generic_bounds (X : Type*) [CatZeroCone X] [EntropyCone X]
    (hf : DependsOnFinite F) (hg : DependsOnFinite G)
    (fw : W.FactorsThrough F) (gw : W.FactorsThrough G) :
    Bounds (entropy (pair F G) - entropy F) (entropy G) (entropy (pair F G) - entropy W)
      (entropy F + entropy G - entropy (pair F G) - entropy W)
      (entropy G - ⟪info X F, info X G⟫) := by
  apply cone_bounds X hf hg fw gw le_rfl
  rw [inner_def, norm_info_sq hf, norm_info_sq hg]
  linarith [lower X hf hg]

variable {L : Type} [Field L] [NumberField L] (X : FiltrationCone L)
  (P : HeightOneSpectrum (𝓞 L))

theorem prime_bounds (hf : DependsOnFinite F) (hg : DependsOnFinite G)
    (fw : W.FactorsThrough F) (gw : W.FactorsThrough G) :
    Bounds (entropy (pair F G) - entropy F) (entropy G) (entropy (pair F G) - entropy W)
      (entropy F + entropy G - entropy (pair F G) - entropy W)
      (entropy G - P.pairing.pair (info X F) (info X G)) :=
  cone_bounds X hf hg fw gw (P.pairing.inner_le_pairing ..) (pairing_le X P hf hg)

theorem residue_bounds (hf : DependsOnFinite F) (hg : DependsOnFinite G)
    (fw : W.FactorsThrough F) (gw : W.FactorsThrough G) :
    Bounds (entropy (pair F G) - entropy F) (entropy G) (entropy (pair F G) - entropy W)
      (entropy F + entropy G - entropy (pair F G) - entropy W)
      (entropy G - ⟪P.red (info X F), P.red (info X G)⟫) := by
  apply cone_bounds X hf hg fw gw (P.inner_le_inner_red ..)
  rw [inner_def, P.norm_red, P.norm_red, norm_info_sq hf, norm_info_sq hg]
  linarith [red_lower X P hf hg]

/-- At every fixed prime, the contraction of squared distance is at most
a quarter of the joint entropy remaining beyond any common statistic. -/
theorem contraction (hf : DependsOnFinite F) (hg : DependsOnFinite G)
    (fw : W.FactorsThrough F) (gw : W.FactorsThrough G) :
    4 * (dist (info X F) (info X G) ^ 2 - dist (P.red (info X F)) (P.red (info X G)) ^ 2) ≤
      entropy (pair F G) - entropy W := by
  have hh := sub_nonneg.mpr (entropy_le_of_factorsThrough (hf.prodMk hg)
    (factorsThrough_pair_left ..))
  have ht := sub_le_sub_left (entropy_le_of_factorsThrough hf fw) (entropy (pair F G))
  have cmp := (generic_bounds X hf hg fw gw).compare (residue_bounds X P hf hg fw gw) hh ht
  rw [dist_sq_eq, dist_sq_eq, P.norm_red, P.norm_red]
  linarith only [cmp,
    le_abs_self ((entropy G - ⟪info X F, info X G⟫) -
      (entropy G - ⟪P.red (info X F), P.red (info X G)⟫))]

end V87
