import V88.Cold
import V88.Tower
import V88.Unpinned

/-! A single homogeneous arithmetic minorant below every given AAC functional
on the normalized plane. The field inequality holds for all layouts at once. -/

open Tensor NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor.Flat
open scoped Classical Pointwise

noncomputable section

namespace V88.Radial

variable {K : Type} [Field K] [NumberField K]
    (F : GeodesicFunctional (𝓞 K)) [F.IsCurved]

theorem minorant :
    ∃ G : GeodesicFunctional (𝓞 K), ∃ (_ : G.IsHomogeneous) (_ : G.IsCurved),
      G.norm = F.norm ∧ G.IsMinimal ∧ G.ObeysLiouville ∧ Places.UnpinnedTests G ∧
      (⇑G.toFunctional ≤ F.toFunctional) ∧
      ∀ {X : Type} [Finite X] (L : Shape V87.Triangle.Point X) (T : X → K),
        (cold G).val L T ≤
          (Format.globalPrice (F.toFunctional.comap Fixed.place)).val L T := by
  obtain ⟨g, le, dist, m⟩ := Tower.below F.toFunctional
  let G : GeodesicFunctional (𝓞 K) :=
    { toFunctional := g
      norm := F.norm
      norm_pos := F.norm_pos
      dist_eq_norm_sub := fun p q => by rw [dist, F.dist_eq_norm_sub] }
  have minimal : G.IsMinimal := m
  have hom : G.IsHomogeneous := Functional.IsMinimal.isHomogeneous (F := G) minimal
  have curve : G.IsCurved :=
    ⟨GeodesicFunctional.IsCurved.norm_zero_one (F := F),
      GeodesicFunctional.IsCurved.tendsto_mul_norm_sub (F := F)⟩
  have law : G.ObeysLiouville := Functional.IsMinimal.obeysLiouville (F := G) minimal
  refine ⟨G,hom,curve,rfl,minimal,law,(Places.iff_unpinned G).mp law,le,?_⟩
  intro X _ L T
  obtain ⟨c,U,hc,h⟩ := Format.clear (𝓞 K) T
  rw [cold_field G L T U c hc h, Format.clear_value _ L T U c hc h]
  apply logBot_mono
  · exact (G.toFunctional.comap Fixed.place).nonneg _
  · let := Fintype.ofFinite X
    rw [Format.size_eq, Format.size_eq, ← Functional.apply_push_eq_comap,
      ← Functional.apply_push_eq_comap]
    exact le _

end V88.Radial
