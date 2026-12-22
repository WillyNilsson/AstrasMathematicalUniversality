import V88.Pieces

/-!
A finite family of signed words in the actual AAC hull test. The list
is made before the form is given. The product formula is used on each
word separately, prior to recombination with possibly large coefficients.
-/

open Finset NumberField Real Tensor TensorClass ValuedPoint
open Fintype (card)
open scoped NumberField.House Classical

noncomputable section

namespace V88

variable {V W X : Type} [Fintype X] {K : Type} [Field K] [NumberField K]
    {g : V → W} {τ : Partitions W X} {B : Set (TensorClass (𝓞 K) V × ℝ)}
    {δ e e' x : ℝ} {S : X → 𝓞 K}

/-- The list in the trivial absolute value version of ImagesInHull, for one image. -/
def Cover (S : X → 𝓞 K) (g : V → W) (τ : Partitions W X)
    (B : Set (TensorClass (𝓞 K) V × ℝ)) (x e δ : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (q : J → TensorClass (𝓞 K) V × ℝ) (R : J → X → 𝓞 K),
    card J ≤ exp e ∧
    (∀ j, q j ∈ B) ∧ (∀ j, R j ∈ (push g (q j).1).images τ) ∧
    ∀ (φ : X → 𝓞 K) (c : NNReal), mass φ ≤ exp c →
      (∀ j, (q j).2 ≤ x + e + δ * c → φ ⬝ᵥ R j = 0) → φ ⬝ᵥ S = 0

theorem cover_iff {a : TensorClass (𝓞 K) V} :
    ImagesInHull δ e (a,x) B ↔
      ∀ ⦃W X : Type⦄ [Fintype X] (g : V → W) (τ : Partitions W X),
        ∀ S ∈ (push g a).images τ, Cover S g τ B x e δ := by
  simp only [ImagesInHull, Cover, forall_abv_lt_exp_iff]

namespace Pieces

variable {D A : Type} [Fintype D] [Fintype A] {a : TensorClass (𝓞 K) V}
    {𝒱 : WeightedValuedPoints K} {u : 𝒱.ι → ℝ} {h b : ℝ}

theorem descent (p : Pieces S ((push g a).images τ) D A (b + h/2))
    (local_hull : ∀ i, ImagesInHull δ e ((𝒱.valuedPoint i).boundBaseChange (a, u i))
      ((𝒱.valuedPoint i).boundBaseChange '' B))
    (count : log (card (𝒱.ι × D × A)) + e ≤ e')
    (slack : e + 𝒱.massCoeff * b < e') :
    Cover S g τ B ((∑ i, 𝒱.weight i * u i) + 𝒱.massCoeff/2 * h) e' 𝒱.massCoeff := by
  choose J _ q R few mem image bound using fun z : 𝒱.ι × D × A =>
    exists_images_val_le (local_hull z.1) (p.legal z.2.1 z.2.2)
  have total : card (Σ z, J z) ≤ exp e' :=
    (card_sigma_le_exp (le_exp_log _) few).trans (exp_le_exp.mpr count)
  refine ⟨Σ z, J z, _, Sigma.uncurry q, Sigma.uncurry R, total, Sigma.forall.2 mem,
    Sigma.forall.2 image, fun φ c hφ vanishes => p.vanish φ fun d => ?_⟩
  let t := (∑ i, 𝒱.weight i * u i) + 𝒱.massCoeff/2 * h + e' + 𝒱.massCoeff * c
  have le (i) : (𝒱.valuedPoint i).val (algebraMap (𝓞 K) _ (φ ⬝ᵥ p.mid d)) ≤
      exp (u i + e - t) :=
    p.finite_le _ φ d fun s => bound (i,d,s) φ t fun j => vanishes ⟨(i,d,s),j⟩
  by_contra ne
  have bad := 𝒱.product_formula ne le (p.norm_le d φ hφ)
  dsimp only [t] at bad
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    WeightedValuedPoints.sum_weight] at bad
  linarith

end Pieces

end V88
