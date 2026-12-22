import V88.House

/-! Field independence of the global AAC comparisons. -/

open Finset NumberField Tensor TensorClass Real
open scoped NumberField.House Pointwise

noncomputable section

namespace V88.Trace

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {V : Type}

theorem asymptotic {δ : ℝ} (pos : 0 ≤ δ)
    (C D : Set (TensorClass (𝓞 K) V × ℝ)) :
    IsAsympRestriction δ (Change.up (inc K L) '' C) (Change.up (inc K L) '' D) ↔
      IsAsympRestriction δ C D := by
  let f := Change.up (V := V) (inc K L)
  constructor
  · rintro ⟨D', sub, fin, h⟩
    obtain ⟨E, hE, finite, rfl⟩ := fin.exists_subset_finite_image_eq sub
    refine ⟨E, hE, finite, ?_⟩
    intro ε hε
    obtain ⟨b, cost⟩ := h ε hε
    refine ⟨b, fun k p hp => ?_⟩
    have mem : f p ∈ k • f '' C := by
      rw [← Set.image_nsmul]
      exact ⟨p, hp, rfl⟩
    have bound := cost k _ mem
    rw [← Set.image_nsmul] at bound
    exact reflect K L p _ bound
  · rintro ⟨E, hE, finite, h⟩
    obtain ⟨c, hc⟩ := row_budget K L
    refine ⟨f '' E, Set.image_mono hE, finite.image _, ?_⟩
    intro ε hε
    obtain ⟨b, cost⟩ := h ε hε
    refine ⟨b + (δ+ε) * c, fun k p hp => ?_⟩
    rw [← Set.image_nsmul] at hp ⊢
    obtain ⟨p, hp, rfl⟩ := hp
    rw [← add_assoc]
    exact preserve K L (add_nonneg pos hε.le) hc p _ (cost k p hp)

theorem transfers (V : Type) : Change.Transfers (inc K L) V := by
  intro p D
  simpa only [Set.image_singleton] using asymptotic K L le_rfl {p} D

/-- This uses the library functional, over the actual rings of integers with
their original seminorm and abv. -/
theorem extend (o : V) (F : Functional (𝓞 K) V) :
    ∃ G : Functional (𝓞 L) V, ∀ b, G (TensorClass.map (inc K L) b) = F b :=
  Change.extend (inc K L) (transfers K L V) o F

end V88.Trace
