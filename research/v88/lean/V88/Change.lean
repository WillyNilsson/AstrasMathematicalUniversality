import V88.IntegralHull

/-!
Preservation and reflection of the AAC hull under an isometric inclusion
of faithfully valued domains with zero seminorm. Both the relations and
the functionals here are those of the source library.
-/

open Finset Tensor TensorClass Real
open scoped Pointwise

noncomputable section

namespace V88.Change

variable {A B V : Type} [ValuedSeminormedRing A] [ValuedSeminormedRing B]
    [IsDomain A] (f : A →+* B)

/-- A tensor with its log bound carried to the larger ring. -/
abbrev up : TensorClass A V × ℝ →+ TensorClass B V × ℝ :=
  (TensorClass.map f).prodMap (.id ℝ)

variable (iso : ∀ a, abv B (f a) = abv A a) (ker : ∀ a : A, abv A a = 0 → a = 0)
    (zero : ∀ a : A, ‖a‖ = 0) (zero' : ∀ b : B, ‖b‖ = 0)

include iso ker zero zero'

theorem hull {δ e : ℝ} (pos : 0 ≤ δ)
    (p : TensorClass A V × ℝ) (C : Set (TensorClass A V × ℝ)) :
    ImagesInHull δ e (up f p) (up f '' C) ↔ ImagesInHull δ e p C := by
  constructor
  · intro h W X _ g τ S hS
    obtain ⟨J, _, _, D, few, mem, image, test⟩ :=
      h g τ (f ∘ S) ((images_push_map g).ge ⟨S, hS, rfl⟩)
    choose q member extension using mem
    obtain rfl := funext extension
    choose R hr hr' using fun j => (images_push_map g).le (image j)
    have hR : Weighted.Strict (fun j => f ∘ R j) (f ∘ S)
        (p.2 + e) (fun j => (q j).2) := by
      intro φ t small
      have mass0 : mass φ ≤ exp (0 : NNReal) := by simp [mass, zero']
      have out := test φ 0 mass0 t (by
        intro j
        rw [← hr' j]
        exact small j)
      simpa using out
    have old := (Weighted.strict_change ker f iso R S _ _).mp hR
    refine ⟨J, _, q, R, few, member, hr, ?_⟩
    intro φ c _ t small
    refine (old φ t small).trans_le ?_
    exact exp_le_exp.mpr (add_le_add_left (le_add_of_nonneg_right
      (mul_nonneg pos (NNReal.coe_nonneg c))) _)
  · intro h W X _ g τ S hS
    obtain ⟨T, ht, rfl⟩ := (images_push_map g).le hS
    obtain ⟨J, _, q, R, few, member, image, test⟩ := h g τ T ht
    have hR : Weighted.Strict R T (p.2 + e) (fun j => (q j).2) := by
      intro φ t small
      have mass0 : mass φ ≤ exp (0 : NNReal) := by simp [mass, zero]
      simpa using test φ 0 mass0 t small
    have new := (Weighted.strict_change ker f iso R T _ _).mpr hR
    refine ⟨J, _, fun j => up f (q j), fun j => f ∘ R j, few,
      fun j => ⟨_, member j, rfl⟩, fun j => (images_push_map g).ge ⟨R j, image j, rfl⟩, ?_⟩
    intro φ c _ t small
    refine (new φ t small).trans_le ?_
    exact exp_le_exp.mpr (add_le_add_left (le_add_of_nonneg_right
      (mul_nonneg pos (NNReal.coe_nonneg c))) _)

/-- The same finite alternatives, exponent and losses work over the larger ring.
For descent, choose a preimage of each alternative once. -/
theorem asymptotic {δ : ℝ} (pos : 0 ≤ δ)
    (C D : Set (TensorClass A V × ℝ)) :
    IsAsympRestriction δ (up f '' C) (up f '' D) ↔ IsAsympRestriction δ C D := by
  constructor
  · rintro ⟨D', sub, fin, h⟩
    obtain ⟨E, hE, finite, rfl⟩ := fin.exists_subset_finite_image_eq sub
    refine ⟨E, hE, finite, ?_⟩
    intro ε hε
    obtain ⟨L, cost⟩ := h ε hε
    refine ⟨L, fun k p hp => ?_⟩
    have mem : up f p ∈ k • up f '' C := by
      rw [← Set.image_nsmul]
      exact ⟨p, hp, rfl⟩
    have bound := cost k _ mem
    rw [← Set.image_nsmul] at bound
    exact (hull f iso ker zero zero' (add_nonneg pos hε.le) p _).mp bound
  · rintro ⟨E, hE, finite, h⟩
    refine ⟨up f '' E, Set.image_mono hE, finite.image _, ?_⟩
    intro ε hε
    obtain ⟨L, cost⟩ := h ε hε
    refine ⟨L, fun k p hp => ?_⟩
    rw [← Set.image_nsmul] at hp ⊢
    obtain ⟨p, hp, rfl⟩ := hp
    exact (hull f iso ker zero zero' (add_nonneg pos hε.le) p _).mpr (cost k p hp)

theorem relation (p : TensorClass A V × ℝ) (D : Set (TensorClass A V × ℝ)) :
    up f p ≼ up f '' D ↔ p ≼ D := by
  simpa only [Set.image_singleton] using asymptotic f iso ker zero zero' le_rfl {p} D

end V88.Change
