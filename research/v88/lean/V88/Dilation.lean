import V88.RingPrice
import V88.Fixed

/-! Pushing AAC partitions agrees with pushing an OpenAI layout. -/

open Tensor TopologicalSpace NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor.Flat
open V87.Triangle
open scoped Classical Pointwise

noncomputable section

namespace V88.Radial

variable {K : Type} [Field K] [NumberField K]
    (F : GeodesicFunctional (𝓞 K)) [F.IsHomogeneous]

open Tensor.TensorClass

abbrev Shape := OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S Y X : Type} [Fintype X]

omit [NumberField K] in
theorem push_part (L : Shape S X) (T : X → 𝓞 K) (f : S → Y) :
    push f (classOf (Format.part L) T) = classOf (Format.part (L.map f)) T := by
  rw [push_classOf_eq]
  refine classOf_congr (Equiv.refl X) (fun _ => rfl) ?_
  intro v x y
  rw [Partitions.push_apply]
  rfl

theorem size_scale (L : Shape Point X) (T : X → 𝓞 K) {a : ℝ} (ha : 0 < a) :
    Format.size (F.toFunctional.comap Fixed.place) (L.map (a • ·)) T =
      Format.size (F.toFunctional.comap Fixed.place) L T ^ a := by
  rw [Format.size_eq, Format.size_eq, ← push_part, Functional.apply_push_eq_comap,
    Functional.comap_comap]
  have e : Fixed.place ∘ (a • ·) = a • (Fixed.place : Point → Plane) := by
    funext x
    exact map_smul Fixed.place a x
  rw [e, GeodesicFunctional.IsHomogeneous.comap_smul _ _ ha]

theorem logarithm {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    logBot (x ^ a) = scaleBot a (logBot x) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h, zero_rpow ha.ne', logBot_zero, scaleBot_bot]
  rw [logBot_of_ne_zero h.ne', scaleBot_coe, logBot_of_ne_zero (rpow_pos_of_pos h a).ne',
    log_rpow h]

theorem field_scale {Z : Type} [Finite Z] (L : Shape Point Z) (T : Z → K)
    {a : ℝ} (ha : 0 < a) :
    let P := Format.globalPrice (F.toFunctional.comap Fixed.place)
    P.val (L.map (a • ·)) T = scaleBot a (P.val L T) := by
  let := Fintype.ofFinite Z
  obtain ⟨d,U,hd,hU⟩ := Format.clear (𝓞 K) T
  dsimp only
  rw [Format.clear_value _ _ T U d hd hU, Format.clear_value _ L T U d hd hU,
    size_scale F L U ha]
  exact logarithm (Format.nonneg ..) ha

end V88.Radial
