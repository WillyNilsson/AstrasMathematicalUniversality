import V88.Dilation
import V88.AllWidths

/-! A calibrated global AAC functional is an OpenAI ColdPrice. -/

open Tensor TopologicalSpace NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor.Flat
open V87.Triangle
open scoped Classical Pointwise

noncomputable section

namespace V88.Radial

variable {K : Type} [Field K] [NumberField K]
    (F : GeodesicFunctional (𝓞 K)) [F.IsHomogeneous]

variable [F.IsCurved]

def cold : ColdPrice K where
  toFlexPrice := (Format.globalPrice (F.toFunctional.comap Fixed.place)).toFlexPrice
  width_nonneg := by
    intro s hs
    rw [← all_widths F s hs]
    exact Format.rate_nonneg _ _ hs
  width_singleton := by
    intro a
    rw [← all_widths F _ (Finset.singleton_nonempty _)]
    exact Format.rate_one ..
  direct := by
    intro X I _ _ s L T hs hL hT
    rw [← all_widths F s hs]
    exact (Format.globalPrice (F.toFunctional.comap Fixed.place)).direct hs hL hT
  hom := by
    intro X _ L T a ha
    exact field_scale F L T ha

theorem cold_value {X : Type} [Finite X] (L : Shape Point X) (T : X → 𝓞 K) :
    (cold F).val L (algebraMap (𝓞 K) K ∘ T) =
      logBot (Format.size (F.toFunctional.comap Fixed.place) L T) :=
  Format.integer_value _ L T

theorem cold_field {X : Type} [Finite X] (L : Shape Point X) (T : X → K)
    (U : X → 𝓞 K) (d : 𝓞 K) (hd : algebraMap (𝓞 K) K d ≠ 0)
    (h : ∀ x, algebraMap (𝓞 K) K (U x) = algebraMap (𝓞 K) K d * T x) :
    (cold F).val L T = logBot (Format.size (F.toFunctional.comap Fixed.place) L U) :=
  Format.clear_value _ L T U d hd h

end V88.Radial
