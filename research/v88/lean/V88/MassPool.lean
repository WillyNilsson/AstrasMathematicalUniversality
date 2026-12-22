import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.MetricSpace.Contracting

/-! A family of disjoint finite bins acts on the full ℓ¹ space,
even when the index sets are infinite. -/
namespace V88.View
open Finset
noncomputable section

abbrev Mass (X : Type*) := lp (fun _ : X => ℝ) 1

variable {X Y : Type*}

theorem mass_sum (w : Mass X) : HasSum (fun i => |w i|) ‖w‖ := by
  simpa using lp.hasSum_norm (by simp) w

theorem finite_mass (w : Mass X) (s : Finset X) : (∑ i ∈ s, |w i|) ≤ ‖w‖ := by
  have h := mass_sum w
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum s (fun i _ => abs_nonneg _)

theorem mass_bound (w : Mass X) {B : ℝ} (pos : 0 ≤ B)
    (test : ∀ s : Finset X, ∑ i ∈ s, |w i| ≤ B) : ‖w‖ ≤ B := by
  rw [← (mass_sum w).tsum_eq]
  exact tsum_le_of_sum_le' pos test

structure Bins (X Y : Type*) where
  bin : X → Finset Y
  sep : ∀ x x' y, y ∈ bin x → y ∈ bin x' → x = x'

namespace Bins

theorem control (A : Bins X Y) (w : Mass Y) (s : Finset X) :
    (∑ i ∈ s, |∑ j ∈ A.bin i, w j|) ≤ ‖w‖ := by
  classical
  have h : (s : Set X).PairwiseDisjoint A.bin := by
    intro x _ x' _ d
    exact disjoint_left.mpr fun {y} h h' => d (A.sep _ _ y h h')
  have upper := finite_mass w (s.biUnion A.bin)
  rw [sum_biUnion h] at upper
  exact le_trans (sum_le_sum (fun i _ => abs_sum_le_sum_abs w (A.bin i))) upper

def gather (A : Bins X Y) (w : Mass Y) : Mass X :=
  ⟨fun i => ∑ j ∈ A.bin i, w j, by
    change Memℓp (fun i => ∑ j ∈ A.bin i, w j) 1
    apply memℓp_gen' (C := ‖w‖)
    intro s
    simpa using control A w s⟩

theorem gather_apply (A : Bins X Y) (w : Mass Y) (i : X) :
    A.gather w i = ∑ j ∈ A.bin i, w j := rfl

theorem le (A : Bins X Y) (w : Mass Y) : ‖A.gather w‖ ≤ ‖w‖ :=
  mass_bound _ (norm_nonneg w) (A.control w)

theorem sub (A : Bins X Y) (w z : Mass Y) :
    A.gather (w-z) = A.gather w - A.gather z := by
  apply lp.ext
  funext i
  change (∑ j ∈ A.bin i, (w j - z j : ℝ)) = (∑ j ∈ A.bin i, w j) - ∑ j ∈ A.bin i, z j
  exact sum_sub_distrib (s := A.bin i) (f := fun j => (w j:ℝ)) (g := fun j => (z j:ℝ))

theorem lipschitz (A : Bins X Y) (w z : Mass Y) :
    dist (A.gather w) (A.gather z) ≤ dist w z := by
  rw [dist_eq_norm,dist_eq_norm,← sub]
  exact A.le _

end Bins
end
end V88.View
