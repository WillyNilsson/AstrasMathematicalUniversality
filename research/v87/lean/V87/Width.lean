import V87.Triangle

/-!
A direct comparison of a three-point shared label. The two planes
carry different types, and the AAC norm need not be Euclidean.
-/

open Tensor TopologicalSpace NumberField Real MeasureTheory ProbabilityTheory Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor.Flat
open scoped RealInnerProductSpace Classical

noncomputable section

namespace V87.Triangle

abbrev Point := OAI.NumberTheory.Transcendence.Tensor.Plane

private def projected (x : Point) (g : Point) := ⟪g, x⟫

private theorem finite (x : Point) : Integrable (projected x) (stdGaussian Point) :=
  IsGaussian.integrable_id.inner_const x

private theorem doubled (f : Point → ℝ) (hf : Integrable f (stdGaussian Point)) :
    2 * (∫ g, f g ∂stdGaussian Point) =
      ∫ g, (f g + f (-g)) ∂stdGaussian Point := by
  let e : Point ≃ₗᵢ[ℝ] Point := LinearIsometryEquiv.neg ℝ
  have em : (stdGaussian Point).map e = stdGaussian Point := stdGaussian_map e
  have he : Integrable (fun g => f (-g)) (stdGaussian Point) :=
    (integrable_map_measure (by rw [em]; exact hf.aestronglyMeasurable)
      e.continuous.aemeasurable).mp (by rwa [em])
  have eq := integral_map (μ := stdGaussian Point) (φ := e) e.continuous.aemeasurable
    (f := f) (by rw [em]; exact hf.aestronglyMeasurable)
  rw [em] at eq
  rw [integral_add hf he, two_mul]
  exact congrArg (_ + ·) eq

private theorem projections (x y z : ℝ) :
    2 * (max x (max y z) + max (-x) (max (-y) (-z))) =
      (max x y + max (-x) (-y)) + (max y z + max (-y) (-z)) +
      (max z x + max (-z) (-x)) := by
  grind

theorem width_three (a b c : Point) :
    2 * width {a, b, c} = width {a, b} + width {b, c} + width {c, a} := by
  let ga := stdGaussian Point
  let edge (x y : Point) := projected x ⊔ projected y
  let top := projected a ⊔ (projected b ⊔ projected c)
  have he (x y : Point) : Integrable (edge x y) ga := (finite x).sup (finite y)
  have ht : Integrable top ga := (finite a).sup (he b c)
  have pair (x y : Point) : width {x, y} =
      sqrt (2 * π) * ∫ g, edge x y g ∂ga := by
    simp [width, Finset.sup'_insert, edge, ga, projected]
  have triple : width {a,b,c} =
      sqrt (2 * π) * ∫ g, top g ∂ga := by
    simp [width, Finset.sup'_insert, top, ga, projected]
  rw [pair, pair, pair, triple]
  let both (f : Point → ℝ) (g : Point) := f g + f (-g)
  have add (f : Point → ℝ) (h : Integrable f ga) : Integrable (both f) ga := by
    refine h.add ?_
    have neg : ga.map (fun x => -x) = ga := stdGaussian_map (LinearIsometryEquiv.neg ℝ)
    apply (integrable_map_measure (by rw [neg]; exact h.aestronglyMeasurable)
      measurable_neg.aemeasurable).mp
    rwa [neg]
  have eq : ∫ g, (2:ℝ) * both top g ∂ga =
      ∫ g, (both (edge a b) g + both (edge b c) g + both (edge c a) g) ∂ga := by
    apply integral_congr_ae
    filter_upwards with g
    simpa [both, edge, top, projected] using projections ⟪g,a⟫ ⟪g,b⟫ ⟪g,c⟫
  have first : Integrable (fun g => both (edge a b) g + both (edge b c) g) ga :=
    (add _ (he a b)).add (add _ (he b c))
  rw [integral_const_mul, integral_add first (add _ (he c a)),
    integral_add (add _ (he a b)) (add _ (he b c))] at eq
  have twice (f : Point → ℝ) (h : Integrable f ga) :
      ∫ g, both f g ∂ga = 2 * ∫ g, f g ∂ga := (doubled f h).symm
  rw [twice _ ht, twice _ (he a b), twice _ (he b c), twice _ (he c a)] at eq
  linear_combination sqrt (2 * π) / 2 * eq


variable {L K : Type} [Field L] [NumberField L] [Field K]
  (F : GeodesicFunctional (𝓞 L)) [F.IsHomogeneous]
  {v : AbsoluteValue K ℝ} (p : PlanePrice v)

/-- Calibrating just the three wire lengths identifies the genuine
OpenAI price with the combined log sizes of the AAC diagrams.
No agreement on the value of the shared label is assumed. -/
theorem match_three {I : Type} [Fintype I] (r : I → ℝ)
    (x y z : I → Plane) (a b : Point) (E : Type) [Fintype E] [Nonempty E]
    (h₁ : width {0, a} = ∑ i, r i * F.dist (x i) (y i))
    (h₂ : width {a, b} = ∑ i, r i * F.dist (y i) (z i))
    (h₃ : width {b, 0} = ∑ i, r i * F.dist (z i) (x i)) :
    p.center (View.copies {a, b} (id : E → E)) =
      ∑ i, r i * log ((Gaussian.Layout.discreteOn {x i, y i, z i} E).size F 1) := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [Price.center_copies, Nat.card_eq_fintype_card, ← mul_assoc, width_three,
    h₁, h₂, h₃, ← sum_add_distrib, ← sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm 2, triangle_size]
  ring

end V87.Triangle
