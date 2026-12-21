import New.Model.Gaussian.Layout.Sums
import V87.Pair

/-!
Minkowski additivity and the upper bound for triangles determine
the AAC value of every triangle. No Euclidean norm assumption.
-/

open Tensor TopologicalSpace NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Pointwise

noncomputable section

namespace V87.Triangle

private theorem pieces (a b c : Plane) :
    ({0, b - a} : NonemptyCompacts Plane) + {0, c - b} + {0, a - c} ≤
      {a, b, c} + {-a, -b, -c} := by
  intro p hp
  rcases hp with ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
  simp at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact ⟨a, by simp, -a, by simp, by module⟩
  · exact ⟨a, by simp, -c, by simp, by module⟩
  · exact ⟨c, by simp, -b, by simp, by module⟩
  · exact ⟨a, by simp, -b, by simp, by module⟩
  · exact ⟨b, by simp, -a, by simp, by module⟩
  · exact ⟨b, by simp, -c, by simp, by module⟩
  · exact ⟨c, by simp, -a, by simp, by module⟩
  · exact ⟨a, by simp, -a, by simp, by module⟩

variable {L : Type} [Field L] [NumberField L] (F : GeodesicFunctional (𝓞 L))
  [F.IsHomogeneous]

theorem rate (a b c : Plane) :
    2 * F.ghzRateOn {a, b, c} = F.dist a b + F.dist b c + F.dist c a := by
  have edges := F.ghzRateOn_mono (pieces a b c)
  rw [F.ghzRateOn_add, F.ghzRateOn_add, F.ghzRateOn_add,
    F.ghzRateOn_pair, F.ghzRateOn_pair, F.ghzRateOn_pair] at edges
  have opposite := F.two_mul_ghzRateOn_triangle_le (-a) (-b) (-c)
  have tr (x y : Plane) : F.dist 0 (y - x) = F.dist x y := by
    simp [F.dist_eq_norm_sub]
  have refl (x y : Plane) : F.dist (-x) (-y) = F.dist x y := by
    rw [F.dist_eq_norm_sub, F.dist_eq_norm_sub, show -y - -x = -(y - x) by module, map_neg_eq_map]
  rw [refl, refl, refl] at opposite
  rw [tr, tr, tr] at edges
  linarith [F.two_mul_ghzRateOn_triangle_le a b c]

theorem triangle_size (a b c : Plane) (E : Type) [Fintype E] [Nonempty E] :
    2 * log ((Gaussian.Layout.discreteOn {a,b,c} E).size F 1) =
      (F.dist a b + F.dist b c + F.dist c a) * log (Fintype.card E) := by
  rw [Gaussian.Layout.size_discreteOn, log_exp, ← mul_assoc, rate]

end V87.Triangle
