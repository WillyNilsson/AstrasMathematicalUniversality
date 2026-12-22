import V88.Radon
import Mathlib.Tactic.Module

/-! A segment meeting the hull gives an identity between two Minkowski sums. -/

open Finset
open scoped Classical Pointwise

noncomputable section

namespace V88.Radial

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem reflected {a b z : E} (h : z ∈ segment ℝ a b) :
    a + b - z ∈ segment ℝ a b := by
  obtain ⟨r,t,hr,ht,e,rfl⟩ := h
  refine ⟨t,r,ht,hr,add_comm .. |>.trans e, ?_⟩
  have ha : a = (r+t) • a := by rw [e, one_smul]
  have hb : b = (r+t) • b := by rw [e, one_smul]
  symm
  calc
    a + b - (r • a + t • b) = (r+t) • a + (r+t) • b - (r • a + t • b) := by
      exact congrArg (· - (r • a + t • b)) (congrArg₂ (· + ·) ha hb)
    _ = _ := by module

theorem hull_split (s : Set E) (a b z : E)
    (seg : z ∈ segment ℝ a b) (inside : z ∈ convexHull ℝ s) :
    convexHull ℝ (insert a (insert b s) + s) = convexHull ℝ (insert a s + insert b s) := by
  apply Set.Subset.antisymm
  · apply convexHull_mono
    rintro _ ⟨x,hx,y,hy,rfl⟩
    rcases hx with e|e|hx
    · subst x
      exact ⟨a,Or.inl rfl,y,Or.inr hy,rfl⟩
    · subst x
      exact ⟨y,Or.inr hy,b,Or.inl rfl,add_comm ..⟩
    exact ⟨x,Or.inr hx,y,Or.inr hy,rfl⟩
  refine convexHull_min ?_ (convex_convexHull ..)
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rcases hx with e|hx
  · subst x
    rcases hy with e|hy
    · subst y
      rw [convexHull_add]
      have h : a + b - z ∈ convexHull ℝ (insert a (insert b s)) := by
        apply (convex_convexHull ℝ (insert a (insert b s))).segment_subset
          (subset_convexHull ℝ _ (Set.mem_insert a _))
          (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert b s)))
        exact reflected seg
      exact ⟨_,h,z,inside,sub_add_cancel ..⟩
    exact subset_convexHull ℝ _ ⟨a,Or.inl rfl,y,hy,rfl⟩
  exact subset_convexHull ℝ _ ⟨y,Or.inr hy,x,hx,add_comm ..⟩

end V88.Radial
