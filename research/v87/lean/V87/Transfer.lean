import V87.Universal
import New.ModP.Family.Entropy

/-!
Realize the comparison theorem in abc-lean's information geometry.
Only the calibration on two binary inputs is used to prove the general
lower bound. It follows here from the stronger independence axiom.
-/

open Function Discrete Finset ModP ModP.CenteredFamily CatZeroCone
open OAI.NumberTheory.Transcendence
open scoped NNReal RealInnerProductSpace

namespace V87

/-- The nonpositive curvature structure used by OpenAI is available on an
Alpöge et al. cone. This is a named proof, not a global instance. -/
theorem catSpace (X : Type*) [CatZeroCone X] : Schanuel.CAT.Space X := by
  constructor
  intro x y t
  let a : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr t.2.2⟩
  let b : ℝ≥0 := ⟨t, t.2.1⟩
  refine ⟨a • x ∔ b • y, fun z => ?_⟩
  have cmp := inner_add_inner_le z (a • x) (b • y)
  rw [CatZeroCone.inner_smul_right, CatZeroCone.inner_smul_right] at cmp
  simp only [dist_sq_eq, norm_coneAdd_sq, CatZeroCone.norm_smul, inner_smul_smul,
    show (a : ℝ) = 1 - t from rfl, show (b : ℝ) = t from rfl] at cmp ⊢
  linarith

variable {α β γ η Ω Λ : Type} [Fintype Ω] [Nonempty Ω] [Fintype Λ] [Nonempty Λ]
variable (X : Type*) [CatZeroCone X] [EntropyCone X]

private theorem joint_info (f : Ω → α) (p : Λ → γ) :
    infoComp X (Prod.map f p) = (infoComp X f).prod (infoComp X p) := by
  obtain ⟨E, D, h⟩ := exists_uniform_pair Ω Λ
  apply eq_of_apply_eq (pair E D)
  rw [infoComp_apply _ h, prod_pair h, infoComp_apply _ h.fst, infoComp_apply _ h.snd]
  exact info_pair (h.independent.comp f p)

private theorem dist_prod (f : Ω → α) (g : Ω → β) (p : Λ → γ) (q : Λ → η) :
    dist (infoComp X (Prod.map f p)) (infoComp X (Prod.map g q)) ^ 2 =
    dist (infoComp X f) (infoComp X g) ^ 2 + dist (infoComp X p) (infoComp X q) ^ 2 := by
  rw [joint_info, joint_info, dist_prod_sq]

/-- The actual information points realize all of the structural assumptions. -/
noncomputable def model : Readings where
  On _ := True
  covers _ := trivial
  prod _ _ := trivial
  D f g := dist (infoComp X f) (infoComp X g) ^ 2
  nested := by
    intro S A B _ _ f g _ h
    let T := uniformVariable S
    have ht := uniform_uniformVariable S
    have le := dist_info_sq_le (X := X) (ht.dependsOnFinite.comp f)
      (Z' := g ∘ T) (fun _ _ e => h e)
    rw [← infoComp_apply _ ht, ← infoComp_apply _ ht, dist_apply, norm_apply, norm_apply,
        norm_infoComp_sq, norm_infoComp_sq] at le
    exact le
  pull := by
    intro S L A B _ _ _ _ l _ _ h f g
    rw [← infoComp_comap h, ← infoComp_comap h, dist_comap]
  double := by
    intro S A B _ _ _ f g
    rw [dist_prod, two_mul]
  realize := by
    intro S _ _ _
    let P := CenteredFamily X S
    let half : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    refine ⟨P, inferInstance, catSpace P, 0, half • (1 : P),
      (fun {_} f => infoComp X f), fun _ _ => rfl, ?_, ?_⟩
    · intro A f
      change dist (infoComp X f) 0 ^ 2 = univ.entropy f
      rw [dist_sq_eq, CatZeroCone.inner_zero_right, CatZeroCone.norm_zero, norm_infoComp_sq]
      ring
    · intro A f
      change 4 * dist (infoComp X f) (half • (1 : CenteredFamily X S)) ^ 2 = _
      rw [dist_sq_eq, CatZeroCone.inner_smul_right, inner_infoComp_one, CatZeroCone.norm_smul,
        mul_pow, norm_one_sq, show (half : ℝ) = 1 / 2 from rfl]
      ring

/-- Two uniform coordinates consume the diameter. -/
theorem calibrated : (model X).Calibrated := by
  let S := Fin 2 × Fin 2
  let T := uniformVariable S
  have ht := uniform_uniformVariable S
  have orth : ⟪infoComp X (Prod.fst : S → Fin 2), infoComp X Prod.snd⟫ = 0 := by
    rw [← inner_apply _ _ T, infoComp_apply _ ht, infoComp_apply _ ht]
    exact ht.independent.inner_eq_zero dependsOnVar_info dependsOnVar_info
  unfold Readings.Calibrated Readings.gap
  change _ - dist (infoComp X (Prod.fst : S → Fin 2)) (infoComp X Prod.snd) ^ 2 = 0
  rw [dist_sq_eq, orth, norm_infoComp_sq, norm_infoComp_sq, isBalanced_fst.entropy_eq,
    isBalanced_snd.entropy_eq]
  ring

theorem variation_le_dist_sq [Fintype α] [Fintype β] (f : Ω → α) (g : Ω → β) :
    univ.condEntropy f g + univ.condEntropy g f ≤ dist (infoComp X f) (infoComp X g) ^ 2 :=
  Readings.variation (calibrated X) f g

theorem finite_pair (f : Ω → α) (g : Ω → β) :
    2 * univ.entropy (fun t => (f t, g t)) - univ.entropy f - univ.entropy g ≤
      dist (infoComp X f) (infoComp X g) ^ 2 :=
  Readings.finite_pair (calibrated X) f g

variable {F : SampleSpace → α} {G : SampleSpace → β} {W : SampleSpace → γ}

/-- The sum of the two missing entropies bounds the squared distance below. -/
theorem lower (hf : DependsOnFinite F) (hg : DependsOnFinite G) :
    2 * entropy (pair F G) - entropy F - entropy G ≤ dist (info X F) (info X G) ^ 2 := by
  obtain ⟨I, f, g, rfl, rfl⟩ := hf.exists_eq_comp_pattern_and hg
  have ht := uniform_pattern I
  rw [show pair (f ∘ pattern I) (g ∘ pattern I) = (fun t => (f t, g t)) ∘ pattern I from rfl,
    ht.entropy_comp, ht.entropy_comp, ht.entropy_comp,
    ← infoComp_apply _ ht, ← infoComp_apply _ ht, CenteredFamily.dist_apply]
  exact finite_pair X f g

/-- Exact Pythagoras for a refinement, including nonuniform fine observations. -/
theorem refinement (hf : DependsOnFinite F) (h : G.FactorsThrough F) :
    dist (info X F) (info X G) ^ 2 = entropy F - entropy G := by
  have hg := hf.of_factorsThrough h
  have eq : entropy (pair F G) = entropy F :=
    le_antisymm (Discrete.entropy_le_of_factorsThrough hf fun _ _ e => Prod.ext e (h e))
      (Discrete.entropy_le_of_factorsThrough (hf.prodMk hg) (factorsThrough_pair_left ..))
  have le := dist_info_sq_le (X := X) hf h
  rw [norm_info_sq hf, norm_info_sq hg] at le
  linarith [lower X hf hg]

/-- Every common coarsening bounds the squared distance from above. -/
theorem upper (hf : DependsOnFinite F) (hg : DependsOnFinite G)
    (wf : W.FactorsThrough F) (wg : W.FactorsThrough G) :
    dist (info X F) (info X G) ^ 2 ≤ entropy (pair F G) - entropy W := by
  have hj := hf.prodMk hg
  have wj : W.FactorsThrough (pair F G) := fun _ _ eq => wf (congrArg Prod.fst eq)
  have four := (sq_nonneg _).trans
    (dist_coneAdd_coneAdd_sq_le_add (info X F) (info X G) (info X (pair F G)) (info X W))
  simp only [inner_def, dist_comm (info X F) (info X (pair F G))] at four
  linarith [refinement X hf wf, refinement X hg wg, refinement X hj wj,
    refinement X hj (factorsThrough_pair_left F G),
    refinement X hj (factorsThrough_pair_right F G)]

/-- If a common statistic captures all mutual information, the bounds agree. -/
theorem equality (hf : DependsOnFinite F) (hg : DependsOnFinite G)
    (wf : W.FactorsThrough F) (wg : W.FactorsThrough G)
    (full : entropy F + entropy G = entropy (pair F G) + entropy W) :
    dist (info X F) (info X G) ^ 2 = 2 * entropy (pair F G) - entropy F - entropy G := by
  linarith [lower X hf hg, upper X hf hg wf wg]

end V87
