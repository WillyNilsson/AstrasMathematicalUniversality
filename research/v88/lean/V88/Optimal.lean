import V88.Greedy
import V88.Clip
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The greedy sets optimize basis sums and positive independent sums.
For a contraction the independent competitors must contain the pivot,
which has relative weight zero. -/

namespace V88.Readings

open Finset Submodule
open scoped Classical

variable {ι V : Type} (K : Type) [Field K] [AddCommGroup V] [Module K V]
  (v : ι → V) (w : ι → ℝ)

def eligible (s b : Finset ι) : Prop := b ⊆ s ∧ LinearIndepOn K v (b : Set ι)

theorem best_card {s b : Finset ι} (h : best K v w s b) :
    b.card = Module.finrank K (columns K v s) := by
  have he : columns K v s = columns K v b := by
    refine le_antisymm ?_ (larger K v h.1)
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact larger K v (filter_subset _ _) (h.2.2 i hi)
  rw [he, col_count K v h.2.1]

variable [FiniteDimensional K V]

theorem dominates {s b a : Finset ι} (h : best K v w s b)
    (ha : eligible K v s a) (x : ℝ) :
    (high w a x).card ≤ (high w b x).card := by
  have lin : LinearIndepOn K v (high w a x : Set ι) :=
    ha.2.mono (filter_subset _ _)
  rw [← col_count K v lin, show (high w b x).card = _ from (rank_at K v w h x).symm]
  apply finrank_mono
  exact larger K v (filter_subset_filter _ ha.1)

theorem best_weight {s b a : Finset ι} (h : best K v w s b)
    (ha : eligible K v s a) (hc : a.card = b.card) :
    ∑ i ∈ a, w i ≤ ∑ i ∈ b, w i :=
  weighted_le w a b hc (dominates K v w h ha)

theorem best_anchored {s b a : Finset ι} (h : best K v w s b)
    (ha : eligible K v s a) (c : ℝ) :
    up (fun i => w i-c) a ≤ up (fun i => w i-c) b := by
  apply up_le
  intro x _
  rw [high_shift, high_shift]
  exact dominates K v w h ha _

end V88.Readings
