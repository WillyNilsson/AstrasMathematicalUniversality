import V88.Grid

/-!
The finite squared comparison at an actual AAC image, for any specified
finite output and any finite support for both systems of partitions.
-/

open Finset NumberField Real Tensor TensorClass Partitions
open Fintype (card)
open scoped NumberField.House Classical

noncomputable section

namespace V88.Grid

variable {W V X Ω K : Type} [Fintype Ω] [Fintype X] [Field K] [NumberField K]
    {Q : Finset W} {I : Q → Type} [∀ v, Fintype (I v)] [∀ v, Nonempty (I v)]
    {κ : Partitions W Ω} {τ : Partitions W X} {μ : Ω → 𝓞 K} {S : X → 𝓞 K}
    {f : Ω → ∀ v, I v} {h b : ℝ} {L : ℕ}

theorem split_image (see : ∀ (v : Q) s t, κ v s t ↔ f s v = f t v)
    (out : ∀ w ∉ Q, (∀ s t, κ w s t) ∧ (∀ o o', τ w o o'))
    (sites : ∀ _ : W, Nonempty Q)
    (width : ∀ v, √(card (I v)) ≤ (2:ℝ)^L)
    (mass : Axis.squares (collect f μ) ≤ exp h) (growth : Axis.distortion K X I L ≤ exp b)
    (image : S ∈ Tensor.images κ μ τ) :
    Nonempty (Pieces S (Tensor.images κ μ τ) (Q → Fin (L+1)) (Q → Bool) (b + h/2)) := by
  obtain ⟨E, hE, rfl⟩ := image
  obtain ⟨u, rel, rfl⟩ := rows_of_box see out sites hE
  dsimp only
  rw [← evaluate]
  refine Axis.assemble _ u _ width mass growth ?_
  intro w good
  rw [evaluate]
  exact ⟨box f w, box_ok see (fun v o o' eq => good v o o' (rel v o o' eq)), rfl⟩

theorem finite [κ.HasFiniteSupport] {g : V → W} {a : TensorClass (𝓞 K) V}
    {𝒱 : WeightedValuedPoints K} {u : 𝒱.ι → ℝ} {e e' δ : ℝ}
    {B : Set (TensorClass (𝓞 K) V × ℝ)}
    (present : push g a = classOf κ μ)
    (see : ∀ (v : Q) s t, κ v s t ↔ f s v = f t v)
    (out : ∀ w ∉ Q, (∀ s t, κ w s t) ∧ (∀ o o', τ w o o'))
    (sites : ∀ _ : W, Nonempty Q)
    (width : ∀ v, √(card (I v)) ≤ (2:ℝ)^L)
    (mass : Axis.squares (collect f μ) ≤ exp h) (growth : Axis.distortion K X I L ≤ exp b)
    (image : S ∈ (push g a).images τ)
    (local_hull : ∀ i, ImagesInHull δ e ((𝒱.valuedPoint i).boundBaseChange (a, u i))
      ((𝒱.valuedPoint i).boundBaseChange '' B))
    (count : log (card (𝒱.ι × (Q → Fin (L+1)) × (Q → Bool))) + e ≤ e')
    (slack : e + 𝒱.massCoeff * b < e') :
    Cover S g τ B ((∑ i, 𝒱.weight i * u i) + 𝒱.massCoeff/2 * h) e' 𝒱.massCoeff := by
  rw [present, images_classOf] at image
  have split := split_image see out sites width mass growth image
  rw [← images_classOf, ← present] at split
  obtain ⟨p⟩ := split
  exact p.descent local_hull count slack

end V88.Grid
