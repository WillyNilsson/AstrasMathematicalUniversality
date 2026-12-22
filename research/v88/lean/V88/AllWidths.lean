import V88.Polygon
import V88.GaussianWidth
import V87.Width

/-! All finite supports, including points on a line and interior points. -/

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

theorem rate_three (a b c : Point) :
    Format.rate (F.toFunctional.comap Fixed.place) {a,b,c} = width {a,b,c} := by
  rw [rate_body F _ (Finset.insert_nonempty ..)]
  have eq : body {a,b,c} (Finset.insert_nonempty ..) =
      ({Fixed.place a,Fixed.place b,Fixed.place c} : NonemptyCompacts Plane) := by
    ext x
    change x ∈ Fixed.place '' (↑({a,b,c} : Finset Point) : Set Point) ↔ _
    simp
  rw [eq]
  have h := V87.Triangle.rate F (Fixed.place a) (Fixed.place b) (Fixed.place c)
  rw [Fixed.distance, Fixed.distance, Fixed.distance, ← Cap.width_pair,
    ← Cap.width_pair b c, ← Cap.width_pair c a] at h
  linarith only [h, V87.Triangle.width_three a b c]

theorem all_widths (s : Finset Point) (hs : s.Nonempty) :
    Format.rate (F.toFunctional.comap Fixed.place) s = width s := by
  let V := Format.rate (F.toFunctional.comap Fixed.place)
  have dim : Module.finrank ℝ Point = 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = _
    simp
  apply sub_eq_zero.mp
  refine reduce dim (fun s => V s - width s) (fun a b c =>
    sub_eq_zero.mpr (rate_three F a b c)) ?_ s hs
  intro t a b z seg inside
  have h : V (insert a (insert b t)) + V t = V (insert a t) + V (insert b t) :=
    rate_split F t a b z seg inside
  linarith only [h, width_split t a b z seg inside]

end V88.Radial
