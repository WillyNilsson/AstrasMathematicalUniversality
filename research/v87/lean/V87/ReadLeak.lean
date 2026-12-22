import V87.Fibres
import V87.Leakage
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice
open Function Finset Real Discrete ModP NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped NNReal RealInnerProductSpace Alphabet
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis
open CatZeroCone

/-! Mutual information from three copies prices or from the residual
distance in one fixed arithmetic space. No identification of mutual
information with an inner product between unrelated reports. -/

noncomputable section

namespace V87.Menu

variable {S K : Type} [Zero S] [DecidableEq S] [Field K]
  {w : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price w v) (s : Finset S)
  {Γ α β : Type} [Fintype Γ] [Nonempty Γ] (f : Γ → α) (g : Γ → β)

theorem by_price :
    w (insert 0 s) * (Law.uniform Γ).MI f g =
    Fibres.saved p s f + Fibres.saved p s g - Fibres.saved p s (f ⊔ᵣ g) := by
  rw [Fibres.saved_eq, Fibres.saved_eq, Fibres.saved_eq, Law.MI, mul_sub, mul_add]

variable {L : Type} [Field L] [NumberField L] (X : FiltrationCone L)
  (Q : HeightOneSpectrum (𝓞 L)) {E : SampleSpace → Γ}

def share (E : SampleSpace → Γ) :=
  Q.pairing.pair (info X (f ∘ E)) (info X (f ∘ E)) -
  dist (Rees.ray Q (info X ((f ⊔ᵣ g) ∘ E)) 1) (Rees.ray Q (info X (g ∘ E)) 1) ^ 2

theorem by_prime (u : Uniform E) :
    (Law.uniform Γ).MI f g = share f g X Q E := by
  have eq := refinement X (u.dependsOnFinite.comp (f ⊔ᵣ g))
    (G := g ∘ E) (fun _ _ h => congrArg Prod.snd h)
  rw [Law.MI, share, pairing_info_eq, inner_self, norm_info_sq (u.dependsOnFinite.comp f),
    Rees.info_dist, one_smul, one_smul, eq, u.entropy_comp, u.entropy_comp, u.entropy_comp,
    Fibres.finite_entropy, Fibres.finite_entropy, Fibres.finite_entropy]
  ring

variable {T ι : Type} [Fintype ι] {B : ι → Type} (F : ∀ j, α → B j)
  (d : ι → ℝ) (m : T → Law α) (ρ : Law T)
  (Z : Γ → T × α)

theorem read_leakage (u : Uniform E) (h : (Law.uniform Γ).map Z = ρ.addVar m) :
    leakage F d m ρ =
      ∑ j, d j * share ((F j ∘ Prod.snd) ∘ Z) (Prod.fst ∘ Z) X Q E := by
  unfold leakage
  rw [← h]
  simp only [Law.MI_map, ← by_prime _ _ X Q u]

theorem price_leakage (h : (Law.uniform Γ).map Z = ρ.addVar m) :
    w (insert 0 s) * leakage F d m ρ = ∑ j, d j *
      (Fibres.saved p s ((F j ∘ Prod.snd) ∘ Z) + Fibres.saved p s (Prod.fst ∘ Z) -
        Fibres.saved p s (((F j ∘ Prod.snd) ∘ Z) ⊔ᵣ (Prod.fst ∘ Z))) := by
  unfold leakage
  rw [← h, mul_sum]
  exact sum_congr rfl fun j _ => by rw [Law.MI_map, mul_left_comm, by_price p s]

end V87.Menu
