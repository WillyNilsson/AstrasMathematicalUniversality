import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The two limits of the loss of one opposite pair, divided by twice
the separation. The multiplicity can be any positive real number. -/
namespace V88.Mark
open Real Filter Topology
noncomputable section

def kernel (k d : ℝ) := log 2 - log (1 + exp (-(k/(2*d))))

lemma cosh_bound (x : ℝ) : 0 ≤ log (cosh x) ∧ log (cosh x) ≤ x^2/2 := by
  have he : 1 ≤ cosh x := by
    nlinarith [cosh_sq x, sq_nonneg (sinh x), cosh_pos x]
  have h := Real.log_le_log (cosh_pos x) (Real.cosh_le_exp_half_sq x)
  rw [Real.log_exp] at h
  exact ⟨log_nonneg he,h⟩

lemma kernel_cosh (k d : ℝ) :
    kernel k d = k/(4*d) - log (cosh (k/(4*d))) := by
  let t := k/(4*d)
  have e : 1+exp (-(k/(2*d))) = 2*cosh t*exp (-t) := by
    rw [cosh_eq,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), add_mul,
      ← exp_add,← exp_add, add_neg_cancel, exp_zero]
    congr 1
    unfold t
    ring_nf
  unfold kernel
  rw [e,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (cosh_pos t).ne',Real.log_exp]
  unfold t
  ring

theorem error (k : ℝ) {d : ℝ} (hd : 0 < d) :
    k - (k^2/8)/d ≤ 4*d*kernel k d ∧ 4*d*kernel k d ≤ k := by
  rw [kernel_cosh]
  obtain ⟨hn,hu⟩ := cosh_bound (k/(4*d))
  have hs : 4*d*(k/(4*d)) = k := by field_simp
  have hb : 4*d*((k/(4*d))^2/2) = (k^2/8)/d := by field_simp; ring
  have h : 0 < 4*d := by positivity
  rw [mul_sub,hs,← hb]
  exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left hu h.le) _,
    sub_le_self _ (mul_nonneg h.le hn)⟩

theorem far (k : ℝ) :
    Tendsto (fun d => 4*d*kernel k d) atTop (𝓝 k) := by
  have h : Tendsto (fun d : ℝ => k - (k^2/8)/d) atTop (𝓝 k) := by
    simpa using (tendsto_const_nhds (x := k)).sub
      (tendsto_id.const_div_atTop (k^2/8))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    ((eventually_gt_atTop 0).mono (fun d hd => (error k hd).1))
    ((eventually_gt_atTop 0).mono (fun d hd => (error k hd).2))

theorem near {k : ℝ} (hk : 0 < k) :
    Tendsto (kernel k) (𝓝[>] 0) (𝓝 (log 2)) := by
  have h : Tendsto (fun d : ℝ => k/(2*d)) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv, mul_inv, mul_assoc]
      using tendsto_inv_nhdsGT_zero.const_mul_atTop (show 0 < k/2 by positivity)
  have hl := ((tendsto_const_nhds (x := (1:ℝ))).add
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h)).log (by norm_num)
  unfold kernel
  simpa [Function.comp_def] using (tendsto_const_nhds (x := log 2)).sub hl

end
end V88.Mark
