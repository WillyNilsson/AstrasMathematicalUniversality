import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Recover the multiplicities of integer Smith orders from the
triangular family of integrated tent responses. -/
namespace V88.Valued
open Finset
noncomputable section

def tent (t s : ℝ) :=
  if 2*s < t then t * Real.log (9*t^2/(4*(t+s)*(2*t-s))) else 0

theorem positive {s t : ℝ} (h : 0 ≤ s) (k : 2*s < t) : 0 < tent t s := by
  have ht : 0 < t := by linarith
  have hp : 0 < 2*t-s := by linarith
  rw [tent,ite_eq_left k]
  apply mul_pos ht (Real.log_pos _)
  rw [one_lt_div (by positivity)]
  nlinarith [sq_pos_of_pos (show 0 < t-2*s by linarith)]

def read (a : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ range (i+1), a j * tent (2*i+1) j

theorem upper_triangle (j i : ℕ) (h : i < j) : tent (2*i+1) j = 0 := by
  have e : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  exact ite_eq_right (by linarith : ¬2*(j:ℝ) < 2*i+1)

theorem read_injective : Function.Injective read := by
  intro a b h
  ext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have e := congrFun h i
    unfold read at e
    rw [sum_range_succ,sum_range_succ] at e
    have old : (∑ j ∈ range i, a j * tent (2*i+1) j) =
        ∑ j ∈ range i, b j * tent (2*i+1) j := by
      exact sum_congr rfl fun j hj => by rw [ih j (mem_range.mp hj)]
    rw [old] at e
    have hp : 0 < tent (2*i+1) i := positive (by positivity) (by linarith)
    exact mul_right_cancel₀ hp.ne' (add_left_cancel e)

end
end V88.Valued
