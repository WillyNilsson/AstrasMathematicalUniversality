import V88.Radon
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-! The four-point relation for the OpenAI Gaussian width. -/

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Flat
open Finset MeasureTheory
open scoped RealInnerProductSpace Classical

noncomputable section

namespace V88.Radial

theorem pointwise (s : Finset Plane) (a b z : Plane)
    (seg : z ∈ segment ℝ a b) (inside : z ∈ convexHull ℝ (s : Set Plane)) (g : Plane) :
    Cap.support (insert a (insert b s)) g + Cap.support s g =
      Cap.support (insert a s) g + Cap.support (insert b s) g := by
  have hs : s.Nonempty := by
    rw [← coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨z,inside⟩
  have lin : IsLinearMap ℝ (fun x : Plane => ⟪x,g⟫) := by
    constructor
    · exact fun _ _ => inner_add_left ..
    exact fun _ _ => real_inner_smul_left ..
  have le : ⟪z,g⟫ ≤ Cap.support s g :=
    convexHull_min (fun x hx => Cap.le_support hx g)
      (convex_halfSpace_le lin (Cap.support s g)) inside
  have low : min ⟪a,g⟫ ⟪b,g⟫ ≤ ⟪z,g⟫ :=
    (convex_halfSpace_ge lin _).segment_subset (min_le_left ⟪a,g⟫ ⟪b,g⟫)
      (min_le_right ⟪a,g⟫ ⟪b,g⟫) seg
  rw [Cap.ins (insert_nonempty ..), Cap.ins hs, Cap.ins hs]
  grind

theorem width_split (s : Finset Plane) (a b z : Plane)
    (seg : z ∈ segment ℝ a b) (inside : z ∈ convexHull ℝ (s : Set Plane)) :
    width (insert a (insert b s)) + width s = width (insert a s) + width (insert b s) := by
  rw [Cap.width_eq, Cap.width_eq, Cap.width_eq, Cap.width_eq, ← mul_add, ← mul_add,
      ← integral_add (Cap.integrable _) (Cap.integrable _),
      ← integral_add (Cap.integrable _) (Cap.integrable _)]
  exact congrArg (_ * ·) (integral_congr_ae (.of_forall (pointwise s a b z seg inside)))

end V88.Radial
