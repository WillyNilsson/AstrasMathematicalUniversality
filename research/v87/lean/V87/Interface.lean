import V87.Pinch
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Refinements
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

/-!
The names below refer to both releases in one Lean environment.
No version of the reading interface is redefined here.
-/

open Function Discrete Finset ModP CatZeroCone
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureCalibration
open scoped NNReal

namespace V87

section
-- The upstream interface takes the digit prime as a local class parameter.
set_option linter.concreteInstances false
variable [Digit] {Ω α β : Type} [Alphabet Ω]
open scoped Alphabet

/-- Both definitions of entropy give the same number on the same statistic. -/
theorem shannon_eq_entropy [Fintype Ω] (f : Ω → α) :
    PeriodBounds.shannon f = univ.entropy f := by
  classical
  have masses (i : Ω) : ((PeriodBounds.unif Ω).map f).weight (f i) =
      univ.prob (f · = f i) := by
    rw [PeriodBounds.weight_map_unif]
    simp [Finset.prob, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [PeriodBounds.shannon, Law.H_eq_avg]
  simp only [masses]
  simp only [PeriodBounds.unif_eq, Law.avg_uniform, smul_eq_mul, Finset.entropy,
    expect_eq_sum_div_card, div_eq_inv_mul, Finset.surprisal, card_univ]

/-- Refinement equality on the finite presentation. -/
theorem across (X : Type*) [CatZeroCone X] [EntropyCone X] (f : Ω → α) (g : Ω → β)
    (h : Refines f g) :
    dist (infoComp X f) (infoComp X g) ^ 2 = PeriodBounds.shannon f - PeriodBounds.shannon g := by
  let := Fintype.ofFinite Ω
  have ht := uniform_uniformVariable Ω
  have eq := refinement X (ht.dependsOnFinite.comp f)
    (G := g ∘ uniformVariable Ω) (fun _ _ e => h e)
  rw [← infoComp_apply _ ht, ← infoComp_apply _ ht, CenteredFamily.dist_apply,
      ht.entropy_comp, ht.entropy_comp] at eq
  rwa [shannon_eq_entropy, shannon_eq_entropy]

/-- The actual OpenAI interface on the actual Alpöge et al. information
families, at each nonnegative time and normalization. -/
theorem reaches (X : Type*) [CatZeroCone X] [EntropyCone X] {t v : ℝ}
    (ht : 0 ≤ t) (hv : 0 ≤ v) :
    Reaches (X := Ω) t v (P := CenteredFamily X Ω)
      (fun {_} f => (Real.toNNReal (t * Real.sqrt v)) • infoComp X f) := by
  apply Reaches.route ht
  intro A B f g h
  rw [dist_smul_smul, mul_pow, across X f g h]
  rw [Real.coe_toNNReal _ (by positivity), mul_pow, Real.sq_sqrt hv, mul_assoc]

/-- The extra lower bound in the notation of OpenAI's conditional entropy. -/
theorem lower_unif (X : Type*) [CatZeroCone X] [EntropyCone X] (f : Ω → α) (g : Ω → β) :
    (PeriodBounds.unif Ω).CE f g + (PeriodBounds.unif Ω).CE g f ≤
      dist (infoComp X f) (infoComp X g) ^ 2 := by
  let := Fintype.ofFinite Ω
  rw [Law.CE, Law.CE, Law.H_pair_comm (PeriodBounds.unif Ω) g f]
  change (PeriodBounds.shannon (f ⊔ᵣ g) - PeriodBounds.shannon g) +
    (PeriodBounds.shannon (f ⊔ᵣ g) - PeriodBounds.shannon f) ≤ _
  simp only [shannon_eq_entropy]
  change (univ.entropy (fun t => (f t, g t)) - univ.entropy g) +
    (univ.entropy (fun t => (f t, g t)) - univ.entropy f) ≤ _
  linarith [finite_pair X f g]

end

end V87
