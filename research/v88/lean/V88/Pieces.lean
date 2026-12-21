import V88.Embedded

/-!
The combination of signed images and the permitted images in each signed
image can have different coefficients. Smallness is required *only* for the
middle images. All equalities are in the ring of integers.
-/

open Finset NumberField Real Tensor
open Fintype (card)
open scoped NumberField.House Classical

noncomputable section

namespace V88

variable {X D A : Type} [Fintype D] [Fintype A] {K : Type} [Field K] [NumberField K]

structure Pieces (S : X → 𝓞 K) (allowed : Set (X → 𝓞 K)) (D A : Type)
    [Fintype D] [Fintype A] (b : ℝ) where
  mid : D → X → 𝓞 K
  inner : D → A → X → 𝓞 K
  coeff : D → 𝓞 K
  sign : D → A → 𝓞 K
  recover : S = ∑ d, coeff d • mid d
  split : ∀ d, mid d = ∑ a, sign d a • inner d a
  legal : ∀ d a, inner d a ∈ allowed
  small : ∀ d o, ‖mid d o‖ ≤ exp b

namespace Axis

variable {V : Type} [Fintype V] [DecidableEq V] [Fintype X]
    {I : V → Type} [∀ v, Fintype (I v)] [∀ v, Nonempty (I v)]

theorem assemble (x : (∀ v, I v) → 𝓞 K) (u : ∀ v, X → I v → Bool) (L : ℕ)
    (width : ∀ v, √(card (I v)) ≤ (2:ℝ)^L)
    {h b : ℝ} (mass : squares x ≤ exp h) (growth : distortion K X I L ≤ exp b)
    {allowed : Set (X → 𝓞 K)}
    (ok : ∀ w : (∀ v, X → I v → Bool), (∀ v o o', u v o = u v o' → w v o = w v o') →
      (fun o => contract x (base w o)) ∈ allowed) :
    Nonempty (Pieces (fun o => contract x (base u o)) allowed
      (V → Fin (L+1)) (V → Bool) (b + h/2)) := by
  obtain ⟨D, valid, small⟩ := bounded x u L width
  refine ⟨⟨fun r o => contract x (rows u D o r),
    fun r s o => contract x (base (piece u D r s) o), fun r => ↑(weight r),
    fun _ s => ↑(sign s), ?_, ?_, ?_, ?_⟩⟩
  · funext o
    rw [Finset.sum_apply]
    exact reconstruct x u valid o
  · intro r
    funext o
    rw [Finset.sum_apply]
    exact pieces x u valid o r
  · exact fun r s => ok _ fun v _ _ h => piece_rel u D r s v h
  · intro r o
    refine (small o r).trans ?_
    rw [exp_add]
    refine mul_le_mul growth ?_ (sqrt_nonneg _) (exp_pos _).le
    rw [sqrt_le_iff, ← exp_nat_mul, show (2 : ℕ) * (h / 2) = h by push_cast; ring]
    exact ⟨(exp_pos _).le, mass⟩

end Axis

namespace Pieces

variable [Fintype X] {S : X → 𝓞 K} {allowed : Set (X → 𝓞 K)} {b : ℝ}
    (p : Pieces S allowed D A b)

theorem norm_le (d : D) (φ : X → 𝓞 K) {c : ℝ} (h : mass φ ≤ exp c) :
    ‖φ ⬝ᵥ p.mid d‖ ≤ exp (c + b) := by
  rw [exp_add]
  calc
    _ ≤ ∑ o, ‖φ o * p.mid d o‖ := norm_sum_le _ _
    _ ≤ ∑ o, ‖φ o‖ * exp b := sum_le_sum fun o _ =>
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (p.small d o) (norm_nonneg _))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right h (exp_pos _).le

theorem finite_le {O : Type} [CommRing O] [Algebra (𝓞 K) O] (v : ValuedPoint O)
    (φ : X → 𝓞 K) (d : D) {t : ℝ}
    (bound : ∀ a, v.val (algebraMap (𝓞 K) O (φ ⬝ᵥ p.inner d a)) ≤ exp t) :
    v.val (algebraMap (𝓞 K) O (φ ⬝ᵥ p.mid d)) ≤ exp t := by
  rw [p.split, dotProduct_sum, map_sum]
  change v.val _ ≤ (⟨exp t, (exp_pos _).le⟩ : NNReal)
  apply v.val.map_sum_le
  intro a _
  rw [dotProduct_smul, smul_eq_mul, map_mul, map_mul]
  exact (mul_le_of_le_one_left' (v.le_one _)).trans (bound a)

include p in
theorem vanish (φ : X → 𝓞 K) (zero : ∀ d, φ ⬝ᵥ p.mid d = 0) : φ ⬝ᵥ S = 0 := by
  rw [p.recover, dotProduct_sum]
  simp only [dotProduct_smul, zero, smul_zero, sum_const_zero]

end Pieces

end V88
