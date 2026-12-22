import V87.Readout
import V87.Sample
open Function Finset Real Discrete ModP NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped NNReal RealInnerProductSpace Alphabet
open scoped Classical

/-!
Empirical entropy as an actual reading, in both conventions.
One sample works simultaneously for the generic and local models.
-/

open CatZeroCone
open OAI.NumberTheory.Transcendence.Schanuel.CAT

noncomputable section

namespace V87.Sampling

set_option linter.concreteInstances false

variable [Digit] {Ω α β : Type} [Alphabet Ω] [Fintype Ω]
  {L : Type} [Field L] [NumberField L] (X : FiltrationCone L)
  (P : HeightOneSpectrum (𝓞 L)) {E : SampleSpace → Ω}

theorem diagonal (A : Arena) (f : Ω → β) :
    - Arena.entropy (A.read f 1) f = (Law.uniform Ω).H f := by
  change - (A.readRay f).bus (A.readRay f 1) = _
  rw [Ray.bus_ray, A.readRay_speed, Real.sq_sqrt (shannon_nonneg _), NNReal.coe_one,
    neg_one_mul, neg_neg, shannon, unif_eq]

theorem local_diagonal (u : Uniform E) (f : Ω → β) :
    - (Rees.ray P (info X (f ∘ E))).bus (Rees.point P (info X (f ∘ E))) =
      (Law.uniform Ω).H f := by
  rw [Rees.info_charge, inner_self, norm_info_sq (u.dependsOnFinite.comp f),
    u.entropy_comp, ← shannon_eq_entropy, shannon, unif_eq]

variable {ι : Type} [Fintype ι] {B : ι → Type} (F : ∀ j, α → B j)
  (d : ι → ℝ) (c : α → ℝ)

def arenaValue (A : Arena) (z : Ω → α) : ℝ :=
  (∑ j, d j * (- Arena.entropy (A.read (F j ∘ z) 1) (F j ∘ z))) +
    (Law.uniform Ω).avg (c ∘ z)

def reesValue (E : SampleSpace → Ω) (z : Ω → α) : ℝ :=
  (∑ j, d j * (- (Rees.ray P (info X ((F j ∘ z) ∘ E))).bus
    (Rees.point P (info X ((F j ∘ z) ∘ E))))) + (Law.uniform Ω).avg (c ∘ z)

theorem arena_eq (A : Arena) (z : Ω → α) :
    arenaValue F d c A z = value F d c ((Law.uniform Ω).map z) := by
  simp only [arenaValue, diagonal, value, Law.H_map, Law.avg_map]
  rfl

theorem rees_eq (u : Uniform E) (z : Ω → α) :
    reesValue X P F d c E z = value F d c ((Law.uniform Ω).map z) := by
  simp only [reesValue, local_diagonal X P u, value, Law.H_map, Law.avg_map]
  rfl

/-- All experiments in any Arena and every fixed prime of every
filtration cone use the same sample, even for signed rewards. -/
theorem experiment (μ : Law α) (hd : ∀ j, 0 ≤ d j) (r : ι → ℕ)
    (hr : ∀ j, (μ.map (F j)).supp.card ≤ r j) :
    ∃ z : Ω → α, (∀ i, z i ∈ μ.supp) ∧
      let v := value F d c ((Law.uniform Ω).map z)
      value F d c μ - (∑ j, d j * budget Ω (r j)) ≤ v ∧
      (∀ A : Arena, arenaValue F d c A z = v) ∧
      (∀ (K : Type) [Field K] [NumberField K] (Y : FiltrationCone K)
        (Q : HeightOneSpectrum (𝓞 K)) (e : SampleSpace → Ω), Uniform e →
        reesValue Y Q F d c e z = v) := by
  obtain ⟨z, hz, h⟩ := bounded Ω F d c μ hd r hr
  exact ⟨z, hz, h, fun A => arena_eq F d c A z, fun _ _ _ Y Q _ u => rees_eq Y Q F d c u z⟩

end V87.Sampling
