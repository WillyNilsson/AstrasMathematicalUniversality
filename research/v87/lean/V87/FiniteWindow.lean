import V87.FiniteRegion
import V87.Window
import V87.Width
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-! The two translated copies, using OpenAI's width and centered price. -/

open OAI.NumberTheory.ExtendedRiemannHypothesis Real Finset MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Flat
open scoped Classical RealInnerProductSpace

noncomputable section

namespace V87.FiniteRegion

abbrev core (x y : Triangle.Point) : Finset Triangle.Point := {0, x - y, x}
abbrev first (x y : Triangle.Point) : Finset Triangle.Point := {0, x - y, x, x - y + x}
abbrev second (x y : Triangle.Point) : Finset Triangle.Point := {0, x - y, x, y}

private theorem from_support (a b c : Finset Triangle.Point)
    (h : ∀ g, Cap.support a g = Cap.support b g + Cap.support c g) :
    width a = width b + width c := by
  rw [Cap.width_eq, Cap.width_eq, Cap.width_eq, ← mul_add,
    ← integral_add (Cap.integrable b) (Cap.integrable c)]
  exact congrArg (_ * ·) (integral_congr_ae (.of_forall h))

theorem rates (x y : Triangle.Point) :
    width (core x y) = (dist 0 x + dist 0 y + dist x y) / 2 ∧
    width (first x y) = dist x y + dist 0 x ∧
    width (second x y) = dist x y + dist 0 y ∧
    width (first x y ∪ second x y) + width (core x y) =
      width (first x y) + width (second x y) := by
  have d : dist (0 : Triangle.Point) (x-y) = dist x y := by rw [dist_zero_left, dist_eq_norm]
  have k : dist (x-y) x = dist 0 y := by simp [dist_eq_norm]
  have f : width (first x y) = width {0,x-y} + width {0,x} := by
    apply from_support
    intro g
    simp [first, Cap.support, sup'_insert, inner_add_left, inner_sub_left]
    grind
  have s : width (second x y) = width {0,x-y} + width {0,y} := by
    apply from_support
    intro g
    simp [second, Cap.support, sup'_insert, inner_sub_left]
    grind
  have un : first x y ∪ second x y = {0,x-y,x,x-y+x,y} := by
    ext z
    simp [first,second]
  have u : width (first x y ∪ second x y) = width {0,x-y} + width {0,x,y} := by
    rw [un]
    apply from_support
    intro g
    simp [Cap.support, sup'_insert, inner_add_left, inner_sub_left]
    grind
  rw [u, f, s]
  simp only [core, Cap.width_triangle, perim3, Cap.width_pair, d, k, dist_comm x 0, dist_comm y 0]
  exact ⟨by ring, trivial, trivial, by ring⟩

variable {Ω X Y D E K : Type} [Field K]

def duplicate (x y : Triangle.Point) (u : Ω → X) (v : Ω → Y) : View Triangle.Point Ω :=
  View.copies {0,x-y} id ⊔ View.copies {x, x-y+x} u ⊔ View.copies {y,x} v

variable [Fintype Ω] [Nonempty Ω] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]

set_option maxHeartbeats 800000 in
theorem duplicate_size (p : PlanePrice (trivAV K)) (x y : Triangle.Point)
    (f : Ω ≃ X × D) (g : Ω ≃ Y × E)
    (det : Function.Injective fun s => ((f s).1, (g s).1)) :
    p.center (duplicate x y (fun s => (f s).1) (fun s => (g s).1)) =
      Region.formula (dist 0 x) (dist 0 y) (dist x y) Ω X Y := by
  have ab : core x y ⊆ first x y := by intro z h; simp [core,first] at h ⊢; tauto
  have ac : core x y ⊆ second x y := by intro z h; simp [core,second] at h ⊢; tauto
  obtain ⟨a,b,c,add⟩ := rates x y
  have price := size p (by simp [core]) ab ac add f g
  rw [a,b,c] at price
  refine Eq.trans (congrArg p.center (le_antisymm ?_ ?_)) price
  · intro z s t h
    exact ⟨⟨fun hz => h.1.1 (by simp at hz; simp [core]; tauto),
      fun hz => h.1.2 (by simp at hz; simp [first]; tauto)⟩,
      fun hz => h.2 (by simp at hz; simp [second]; tauto)⟩
  · intro z s t h
    have same : z ∈ core x y → s = t := by
      intro hz
      simp [core] at hz
      rcases hz with hz|hz|hz
      · exact h.1.1 (by simp [hz])
      · exact h.1.1 (by simp [hz])
      · exact det (Prod.ext (h.1.2 (by simp [hz])) (h.2 (by simp [hz])))
    refine ⟨⟨same, ?_⟩, ?_⟩
    · intro hz
      by_cases k : z ∈ core x y
      · exact congrArg (fun s => (f s).1) (same k)
      · exact h.1.2 (by simp [first,core] at hz k ⊢; tauto)
    · intro hz
      by_cases k : z ∈ core x y
      · exact congrArg (fun s => (g s).1) (same k)
      · exact h.2 (by simp [second,core] at hz k ⊢; tauto)

end V87.FiniteRegion
