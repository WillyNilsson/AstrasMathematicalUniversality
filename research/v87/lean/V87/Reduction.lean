import V87.Interface
import New.Lift.FiltrationCone.LocalPairing

/-!
Comparison at one fixed prime, as distinct from the varying-prime
ultralimit. Reduction already carries the complete uniform patterns to the
corresponding patterns. Equivariance and the norm identity force it to carry
every finite observation to its counterpart, including uneven fibres.
-/

open Function NumberField IsDedekindDomain Discrete CatZeroCone
  CatZeroCone.Ultralimit ModP Filter ParabolicBundle FiltrationCone
open scoped NNReal RealInnerProductSpace

namespace V87

variable {α β γ : Type} {F : SampleSpace → α} {G : SampleSpace → β} {W : SampleSpace → γ}

/-- Agreement on full patterns extends to readings. The two maps need not
have the same domain and the contraction need not be an isometry. -/
theorem map_info {X Y E : Type*} [CatZeroCone X] [EntropyCone X] [CatZeroCone Y] [EntropyCone Y]
    [CatZeroCone E] [MulAction LocalPerm E] [IsIsometricSMul LocalPerm E]
    {f : X → E} {j : Y → E} (hf : IsNormPreservingContraction f) (hj : IsConeEmbedding j)
    (action : ∀ (g : LocalPerm) (x : X), f (g • x) = g • f x)
    (lift : ∀ (g : LocalPerm) (y : Y), j (g • y) = g • j y)
    (patterns : ∀ s, f (EntropyCone.point X (.block 1 s)) =
      j (EntropyCone.point Y (.block 1 s))) (h : DependsOnFinite F) :
    f (info X F) = j (info Y F) := by
  let z := f (info X F)
  let y := hj.nearest z
  have known : DependsOnVar z F := by
    intro g hg
    unfold z
    rw [← action, dependsOnVar_info g hg]
  have projected : DependsOnVar y F := .nearest hj lift known
  have mass : ‖z‖ ^ 2 = entropy F := by unfold z; rw [hf.map_norm, norm_info_sq h]
  have short : ‖y‖ ≤ ‖z‖ := hj.norm_nearest_le z
  have le : ‖y‖ ^ 2 ≤ entropy F := (pow_le_pow_left₀ dist_nonneg short 2).trans_eq mass
  obtain ⟨s, hs⟩ := id h
  let p := EntropyCone.point X (.block 1 s)
  let q := EntropyCone.point Y (.block 1 s)
  have link : entropy F ≤ ⟪info Y F, y⟫ := calc
    _ = ⟪p, info X F⟫ := by
      rw [← norm_info_sq (X := X) h, info_eq_condProj hs, inner_condProj_self]
    _ ≤ ⟪j q, z⟫ := by rw [show j q = f p from (patterns s).symm]; exact hf.inner_le_inner_map ..
    _ ≤ ⟪q, y⟫ := by rw [inner_comm, inner_comm q]; exact hj.inner_le_inner_nearest ..
    _ ≤ ⟪info Y F, y⟫ := by rw [info_eq_condProj hs]; exact projected.inner_le_inner_condProj _
  have eq : info Y F = y := eq_of_norm_sq_add_norm_sq_le_two_mul_inner
    (by rw [norm_info_sq h]; linarith)
  have full : ‖z‖ ≤ ‖y‖ :=
    le_of_sq_le_sq (by rw [mass, ← eq, norm_info_sq h]) dist_nonneg
  exact (hj.apply_nearest_of_norm_le full).symm.trans (congrArg j eq.symm)

variable {L : Type} [Field L] [NumberField L] (X : FiltrationCone L)
  (P : HeightOneSpectrum (𝓞 L))

/-- The nonuniform extension of HeightOneSpectrum.red_info. -/
theorem red_info (h : DependsOnFinite F) :
    P.red (info X F) = ofConst _ (info (X.fibre P).M.Filtration F) :=
  map_info P.isNormPreservingContraction isConeEmbedding_ofConst P.red_localPerm
    (fun g y => ofConst_group_smul y g) (fun s => P.red_point (.block 1 s)) h

/-- Each fixed prime still sees the variation of information. -/
theorem red_lower (hf : DependsOnFinite F) (hg : DependsOnFinite G) :
    2 * entropy (pair F G) - entropy F - entropy G ≤
      dist (P.red (info X F)) (P.red (info X G)) ^ 2 := by
  rw [red_info X P hf, red_info X P hg, isConeEmbedding_ofConst.isometry.dist_eq]
  exact lower _ hf hg

/-- Local arithmetic pairings on observations are capped by mutual information. -/
theorem pairing_le (hf : DependsOnFinite F) (hg : DependsOnFinite G) :
    P.pairing.pair (info X F) (info X G) ≤ entropy F + entropy G - entropy (pair F G) := by
  refine le_trans (P.pairing_le_inner_red ..) ?_
  rw [inner_def, P.norm_red, P.norm_red, norm_info_sq hf, norm_info_sq hg]
  linarith [red_lower X P hf hg]

end V87
