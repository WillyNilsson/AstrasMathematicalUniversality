import V88.Metric
import V88.One
import V88.Six

/-!
One fixed map from the OpenAI plane works for all balanced translated
experiments in the AAC curvature normalization. It also identifies the
quotations for the original two reports at every possible auxiliary site.
-/

open Tensor NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open V87

noncomputable section

namespace V88.Fixed

def place : Triangle.Point →ₗ[ℝ] Plane where
  toFun x := (x 0 / √2, x 1)
  map_add' x y := by ext <;> simp [add_div]
  map_smul' t x := by ext <;> simp [mul_div_assoc]

variable {R : Type} [ValuedSeminormedRing R] (G : GeodesicFunctional R)
    [G.IsCurved]

theorem distance (x y : Triangle.Point) : G.dist (place x) (place y) = dist x y := by
  rw [Rigid.wire, dist_comm x y, dist_eq_norm, ← sqrt_sq (norm_nonneg (y-x)),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  congr 1
  change 2 * (y 0 / √2 - x 0 / √2)^2 + (y 1 - x 1)^2 =
    ‖y 0 - x 0‖^2 + ‖y 1 - x 1‖^2
  rw [← sub_div, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

theorem origin (x : Triangle.Point) : G.dist 0 (place x) = dist 0 x := by
  simpa only [map_zero] using distance G 0 x

variable {L K : Type} [Field L] [NumberField L] [Field K]
    (F : GeodesicFunctional (𝓞 L)) [F.IsCurved] [F.IsHomogeneous]
    {Ω X Y D E : Type} [Fintype Ω] [Nonempty Ω]
      [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
      [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]

theorem agreement (p : PlanePrice (trivAV K)) (x y : Triangle.Point)
    (f : Ω ≃ X × D) (g : Ω ≃ Y × E)
    (joint : Function.Injective (fun s => ((f s).1,(g s).1))) :
    p.center (FiniteRegion.duplicate x y (fun s => (f s).1) (fun s => (g s).1)) =
      log ((Region.duplicate (place x) (place y) (fun s => (f s).1)
        (fun s => (g s).1)).size F 1) := by
  rw [FiniteRegion.duplicate_size p x y f g joint,
    Region.duplicate_size F (place x) (place y) f g joint, origin, origin, distance]

theorem common_bound (p : PlanePrice (trivAV K)) (x y z : Triangle.Point)
    (f : Ω → X) (g : Ω → Y) :
    max (p.center (Relay.original x y f g))
      (log ((Relay.originalAAC (place x) (place y) f g).size F 1)) ≤
      Relay.bound (dist 0 x) (dist 0 y) (dist 0 z) (dist z x) (dist z y) Ω X Y := by
  apply max_le (Relay.upper p x y z f g)
  simpa only [origin, distance] using Relay.upperAAC F (place x) (place y) (place z) f g

end V88.Fixed
