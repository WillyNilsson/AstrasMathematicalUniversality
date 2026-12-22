import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Projection tails in the comparison between exterior and symmetric
powers. Includes the limit at the puncture for each strictly positive
threshold, without a uniform assertion as the threshold goes to zero. -/

namespace V88.Valued
open Real Filter Topology
noncomputable section

theorem dyadic_step (s : ℝ) (hs : 0 < s) :
    1/(exp s-1) = 1/(exp s+1) + 2/(exp (2*s)-1) := by
  have h : 0 < exp s - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hs)
  have he : 0 < exp (2*s) - 1 :=
    sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  field_simp
  rw [two_mul s,exp_add]
  ring

theorem small_tail {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    t / (exp (t*s)-1) ≤ (4/s^2)/t := by
  have h : 0 < exp (t*s) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have ha := add_one_le_exp (t*s/2)
  have he : (t*s/2)^2 ≤ exp (t*s)-1 := by
    rw [show t*s = t*s/2+t*s/2 by ring,exp_add]
    nlinarith [show 0 < t*s by positivity, exp_pos (t*s/2)]
  field_simp
  nlinarith

theorem dyadic_tail (s : ℝ) (hs : 0 < s) :
    HasSum (fun j : ℕ => (2:ℝ)^j / (exp (2^j*s)+1)) (1/(exp s-1)) := by
  let e (j : ℕ) := (2:ℝ)^j / (exp (2^j*s)-1)
  have step (j : ℕ) :
      e j = 2^j/(exp (2^j*s)+1) + e (j+1) := by
    have q := congrArg (fun x : ℝ => 2^j*x) (dyadic_step (2^j*s) (by positivity))
    dsimp [e]
    rw [pow_succ,show (2:ℝ)^j*2*s=2*(2^j*s) by ring]
    simpa only [mul_add,mul_div_assoc',mul_one] using q
  have ht : Tendsto e atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (x := (0:ℝ)))
      ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).const_div_atTop
        (4/s^2)) ?_ ?_
    · intro j
      exact div_nonneg (by positivity)
        (sub_nonneg.mpr (one_lt_exp_iff.mpr (show 0 < 2^j*s by positivity)).le)
    · intro j
      exact small_tail hs (by positivity)
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity)]
  have he (m : ℕ) : ∑ j ∈ Finset.range m, (2:ℝ)^j / (exp (2^j*s)+1) =
      1/(exp s-1) - e m := by
    induction m with
    | zero => simp [e]
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,step k]
      ring
  simp_rw [he]
  simpa using (tendsto_const_nhds (x := 1/(exp s-1))).sub ht

end
end V88.Valued
