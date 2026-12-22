import V88.LadderRound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp

/-! No asymptotic for primes is needed. A finite telescoping
comparison bounds the sum of all the local errors. -/
namespace V88.Ladder
open Finset Real
noncomputable section

def inc (i : ℕ) := log ((i:ℝ)+1) - log i

theorem inc_pos {i : ℕ} (p : 0 < i) : 0 < inc i :=
  sub_pos.mpr (log_lt_log (by exact_mod_cast p) (by linarith))

theorem inc_le {x : ℝ} (p : 0 < x) :
    log (x+1)-log x ≤ 1/x := by
  have h := log_le_sub_one_of_pos (div_pos (show 0 < x+1 by linarith) p)
  rw [log_div (by linarith) p.ne'] at h
  convert h using 1
  field_simp
  ring

theorem inc_sum {a b : ℕ} (le : a ≤ b) :
    ∑ i ∈ Ico a b, inc i = log b - log a := by
  simpa [inc] using sum_Ico_sub (fun i : ℕ => log i) le

def major (x : ℝ) := log x/x^2 + 1/(x^2-1)

def remaining (x : ℝ) := (log x+2)/(x-1)

theorem major_pos {x : ℝ} (p : 2 ≤ x) : 0 ≤ major x := by
  exact add_nonneg (div_nonneg (log_nonneg (by linarith)) (sq_nonneg _))
    (div_nonneg zero_le_one (by nlinarith))

theorem tail_step {x : ℝ} (p : 2 ≤ x) :
    major x ≤ remaining x-remaining (x+1) := by
  have a : 0 < x := by linarith
  have b : 0 < x-1 := by linarith
  have m : 0 < x*(x-1) := mul_pos a b
  have e : x*(x-1) ≤ x^2 := by nlinarith
  have e' : x*(x-1) ≤ x^2-1 := by nlinarith
  have h : log x/x^2 ≤ log x/(x*(x-1)) :=
    div_le_div_of_nonneg_left (log_nonneg (by linarith)) m e
  have h' := one_div_le_one_div_of_le m e'
  apply le_trans (add_le_add h h')
  have k := inc_le a
  change _ ≤ (log x+2)/(x-1) - (log (x+1)+2)/(x+1-1)
  rw [add_sub_cancel_right]
  field_simp
  have kk := (le_div_iff₀ a).mp k
  nlinarith [mul_le_mul_of_nonneg_right kk b.le]

theorem budget {N : ℕ} (ge : 2 ≤ N) :
    ∑ i ∈ Ico 2 N, major i ≤ log 2 + 2 := by
  have h (i : ℕ) (hi : i ∈ Ico 2 N) :
      major i ≤ -remaining (i+1:ℕ) - -remaining i := by
    have e : (2:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
    push_cast
    linarith [tail_step e]
  have k := sum_le_sum h
  rw [sum_Ico_sub (fun i : ℕ => -remaining i) ge] at k
  have nn : 0 ≤ remaining N := by
    unfold remaining
    have a : (2:ℝ) ≤ N := by exact_mod_cast ge
    exact div_nonneg (add_nonneg (log_nonneg (by linarith)) (by norm_num)) (by linarith)
  have f : remaining ((2:ℕ):ℝ) = log 2+2 := by norm_num [remaining]
  linarith

end
end V88.Ladder
