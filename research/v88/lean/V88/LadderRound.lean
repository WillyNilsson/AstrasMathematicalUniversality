import V88.ContactMass
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean

/-! Rounding cumulative weights costs at most the initial drop
regardless of how many factorial filters are used. -/
namespace V88.Ladder
open Finset
noncomputable section

def value (n : ℕ) (w z : ℕ → ℝ) :=
  ∑ i ∈ range n, (w (i+1)-w i)*z i

theorem parts (n : ℕ) (w z : ℕ → ℝ) :
    value n w z = w n*z n-w 0*z 0 +
      ∑ i ∈ range n, w (i+1)*(z i-z (i+1)) := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value,sum_range_succ,← value,ih,sum_range_succ]
    ring

theorem error (n : ℕ) (u w z : ℕ → ℝ)
    (hu : u 0 = 0) (hw : w 0 = 0) (last : z n = 0)
    (dec : ∀ i < n, z (i+1) ≤ z i)
    (grid : ∀ i, 0 ≤ w i-u i ∧ w i-u i ≤ 1) :
    0 ≤ value n w z-value n u z ∧ value n w z-value n u z ≤ z 0 := by
  rw [parts,parts,hu,hw,last]
  simp only [zero_mul,mul_zero,sub_zero,zero_add,← sum_sub_distrib]
  constructor
  · apply sum_nonneg
    intro i hi
    rw [← sub_mul]
    exact mul_nonneg (grid _).1 (sub_nonneg.mpr (dec i (mem_range.mp hi)))
  have h := sum_range_sub' z n
  rw [last,sub_zero] at h
  apply le_trans _ h.le
  apply sum_le_sum
  intro i hi
  rw [← sub_mul]
  exact mul_le_of_le_one_left (sub_nonneg.mpr (dec i (mem_range.mp hi))) (grid _).2

def floor (w : ℕ → ℝ) (i : ℕ) : ℝ := ⌊w i⌋

theorem rounded (n : ℕ) (w z : ℕ → ℝ) (hw : w 0 = 0) (last : z n = 0)
    (dec : ∀ i < n, z (i+1) ≤ z i) :
    0 ≤ value n w z-value n (floor w) z ∧ value n w z-value n (floor w) z ≤ z 0 := by
  apply error _ _ _ _ (by simp [floor,hw]) hw last dec
  intro i
  exact ⟨sub_nonneg.mpr (Int.floor_le _), by unfold floor; linarith [Int.lt_floor_add_one (w i)]⟩

end
end V88.Ladder
