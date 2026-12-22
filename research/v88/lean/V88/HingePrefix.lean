import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Convex duality for a sorted list of orders. The Smith formula
identifying these prefixes with minima over minors is used separately. -/

namespace V88.Valued
open Finset
noncomputable section

def hinge (a : ℕ → ℝ) (r : ℕ) (t : ℝ) :=
  ∑ j ∈ range r, max (t - a j) 0

def affine (a : ℕ → ℝ) (m : ℕ) (t : ℝ) :=
  m*t - ∑ j ∈ range m, a j

lemma affine_eq (a : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    affine a m t = ∑ j ∈ range m, (t-a j) := by
  simp [affine,sum_sub_distrib]

lemma affine_le (a : ℕ → ℝ) {m r : ℕ} (hm : m ≤ r) (t : ℝ) :
    affine a m t ≤ hinge a r t := by
  rw [affine_eq]
  refine le_trans (sum_le_sum (s := range m) (fun i _ => le_max_left (t-a i) 0)) ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono hm) (by intros; exact le_max_right _ _)

lemma sharp (a : ℕ → ℝ) {m r : ℕ} (hm : m ≤ r) (t : ℝ)
    (lo : ∀ i, i < m → a i ≤ t) (hi : ∀ i, m ≤ i → i < r → t ≤ a i) :
    affine a m t = hinge a r t := by
  rw [affine_eq]
  trans ∑ j ∈ range m, max (t-a j) 0
  · apply sum_congr rfl
    intro i hi'
    exact (max_eq_left (sub_nonneg.mpr (lo _ (mem_range.mp hi')))).symm
  apply sum_subset (range_mono hm)
  intro i h k
  exact max_eq_right (sub_nonpos.mpr (hi i (le_of_not_gt (mt mem_range.mpr k)) (mem_range.mp h)))

theorem envelope (a : ℕ → ℝ) (ha : Monotone a) (r : ℕ) (t : ℝ) :
    IsGreatest {z | ∃ m ≤ r, affine a m t = z} (hinge a r t) := by
  refine ⟨?_,?_⟩
  · let Q (n : ℕ) := n = r ∨ t ≤ a n
    have hex : ∃ n, Q n := ⟨r,Or.inl rfl⟩
    let m := Nat.find hex
    have hm : m ≤ r := Nat.find_min' hex (Or.inl rfl)
    refine ⟨m,hm,sharp a hm t (fun i hi => ?_) (fun i hi hr => ?_)⟩
    · exact le_of_not_gt fun h => Nat.find_min hex hi (Or.inr h.le)
    rcases (show Q m from Nat.find_spec hex) with h|h
    · omega
    exact h.trans (ha hi)
  rintro z ⟨m,hm,rfl⟩
  exact affine_le a hm t

theorem dual (a : ℕ → ℝ) (ha : Monotone a) {m r : ℕ} (hm : m ≤ r) :
    IsGreatest {z | ∃ t, m*t - hinge a r t = z} (∑ j ∈ range m, a j) := by
  refine ⟨⟨a m,?_⟩,?_⟩
  · rw [← sharp a hm (a m) (fun _ h => ha h.le) (fun _ h _ => ha h)]
    unfold affine
    ring
  rintro _ ⟨t,rfl⟩
  have hh := affine_le a hm t
  unfold affine at hh
  linarith

end
end V88.Valued
