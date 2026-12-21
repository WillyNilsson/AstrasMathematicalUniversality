import V87.Experiment
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice
open Function Finset Real Discrete ModP NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped NNReal RealInnerProductSpace Alphabet
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis
open CatZeroCone

/-!
Read the information of a report using actual copies in the Dedekind
zeta tensor price. The residual is the average cost of its individual
fibres, even when they have different cardinalities.
-/

noncomputable section

namespace V87.Fibres

variable {S K : Type} [Zero S] [DecidableEq S] [Field K]
  {w : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price w v) (s : Finset S)
  {Ω α β : Type} [Fintype Ω] [Nonempty Ω]

def residual (f : Ω → α) : ℝ :=
  (Law.uniform Ω).avg fun x =>
    p.center (View.copies s (id : {y // f y = f x} → _))

def saved (f : Ω → α) : ℝ :=
  p.center (View.copies s (id : Ω → Ω)) - residual p s f

theorem saved_eq (f : Ω → α) :
    saved p s f = w (insert 0 s) * (Law.uniform Ω).H f := by
  rw [saved, residual, Law.H_eq_avg, ← Law.avg_const_mul,
    ← Law.avg_const (Law.uniform Ω) (p.center _), ← Law.avg_sub]
  refine Law.avg_congr fun x _ => ?_
  have eq : ((Law.uniform Ω).map f).weight (f x) =
      (Nat.card {y // f y = f x} : ℝ) / Nat.card Ω := by
    rw [Law.weight_map, Law.uniform, Law.prob_uniformOn]
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let : Nonempty {y // f y = f x} := ⟨⟨x, rfl⟩⟩
  rw [p.center_copies, p.center_copies, eq,
    log_div (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  ring

variable {L : Type} [Field L] [NumberField L] (X : FiltrationCone L)
  (P : HeightOneSpectrum (𝓞 L)) {E : SampleSpace → Ω}

theorem finite_entropy (f : Ω → α) : (Law.uniform Ω).H f = univ.entropy f := by
  have masses (i : Ω) : ((Law.uniform Ω).map f).weight (f i) = univ.prob (f · = f i) := by
    rw [Law.weight_map, Law.uniform, Law.prob_uniformOn]
    simp [Finset.prob]
  rw [Law.H_eq_avg]
  simp only [masses, Law.avg_uniform, smul_eq_mul, Finset.entropy,
    expect_eq_sum_div_card, div_eq_inv_mul, Finset.surprisal, card_univ]

/-- Every sample size, with arbitrary unequal fibres. -/
theorem at_prime (u : Uniform E) (f : Ω → α) :
    saved p s f = w (insert 0 s) *
      P.pairing.pair (info X (f ∘ E)) (info X (f ∘ E)) := by
  rw [saved_eq, finite_entropy, pairing_info_eq, inner_self, norm_info_sq (u.dependsOnFinite.comp f),
    u.entropy_comp]

theorem nested (u : Uniform E) {f : Ω → α} {g : Ω → β}
    (h : ∀ i j, f i = f j → g i = g j) :
    residual p s g - residual p s f = w (insert 0 s) *
      dist (Rees.ray P (info X (f ∘ E)) 1) (Rees.ray P (info X (g ∘ E)) 1) ^ 2 := by
  have eq := refinement X (u.dependsOnFinite.comp f)
    (G := g ∘ E) (fun _ _ e => h _ _ e)
  rw [Rees.info_dist, one_smul, one_smul, eq, u.entropy_comp, u.entropy_comp,
    ← finite_entropy, ← finite_entropy, mul_sub, ← saved_eq p s, ← saved_eq p s, saved, saved]
  ring

set_option linter.concreteInstances false

section
variable [Digit] [Alphabet Ω] (A : Arena)

theorem in_arena (f : Ω → α) :
    saved p s f = w (insert 0 s) * (- Arena.entropy (A.read f 1) f) := by
  rw [saved_eq, Sampling.diagonal]

end
end V87.Fibres
