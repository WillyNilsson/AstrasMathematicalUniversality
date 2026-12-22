import V88.OrderRate
import V88.OrderDecision
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A rank-two comparison with rational spacing supplies every
positive threshold asymptotically. -/
namespace V88.OrderRate
open Set Real Filter Topology
noncomputable section

def value (A K g : ℝ) := K*g*log (2 / (1 + exp (-A/g)))

theorem reaches {A t : ℝ} (ha : 0 < A) (ht : 0 < t)
    {K : ℕ → ℝ} (wide : Tendsto K atTop atTop) :
    Tendsto (fun n => value A (K n) (t / K n)) atTop (𝓝 (t*log 2)) := by
  have neg : Tendsto (fun n => -(A/t*K n)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (wide.const_mul_atTop (div_pos ha ht))
  have small : Tendsto (fun n => exp (-(A/t*K n))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp neg
  have arg : Tendsto (fun n => 2 / (1 + exp (-(A/t*K n)))) atTop (𝓝 2) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (2:ℝ))).div
      (small.const_add 1) (by norm_num : (1:ℝ)+0 ≠ 0)
  apply ((arg.log (by norm_num)).const_mul t).congr'
  filter_upwards [wide.eventually (eventually_gt_atTop 0)] with n hn
  rw [value,mul_div_cancel₀ _ hn.ne',show -A/(t/K n) = -(A/t*K n) by field_simp]

theorem rational {A K a b g : ℝ} (p : 0 < g)
    (lo : a < value A K g) (hi : value A K g < b) :
    ∃ r : {r : ℚ // 0 < r}, a < value A K r.val ∧ value A K r.val < b := by
  have hc : ContinuousAt (value A K) g := by
    unfold value
    have gg : g ≠ 0 := p.ne'
    have nz : 1 + exp (-A/g) ≠ 0 := by positivity
    have nz' : 2 / (1+exp (-A/g)) ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have h : {x : ℝ | 0 < x ∧ a < value A K x ∧ value A K x < b} ∈ 𝓝 g :=
    inter_mem (lt_mem_nhds p) (hc (Ioo_mem_nhds lo hi))
  obtain ⟨l,u,⟨hl,hu⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨r,lr,ru⟩ := exists_rat_btwn (hl.trans hu)
  obtain ⟨pos,rest⟩ := sub ⟨lr,ru⟩
  exact ⟨⟨r,by exact_mod_cast pos⟩,rest⟩

theorem dense {A : ℝ} (ha : 0 < A) {K : ℕ → ℝ} (wide : Tendsto K atTop atTop)
    (a b : ℝ) (nn : 0 ≤ a) (lt : a < b) :
    ∀ᶠ n in atTop, ∃ r : {r : ℚ // 0 < r},
      a < value A (K n) r.val ∧ value A (K n) r.val < b := by
  obtain ⟨x,ax,xb⟩ := exists_between lt
  have l := log_pos (show (1:ℝ) < 2 by norm_num)
  have p := div_pos (nn.trans_lt ax) l
  have r := reaches ha p wide
  rw [div_mul_cancel₀ _ l.ne'] at r
  filter_upwards [r.eventually (Ioo_mem_nhds ax xb),
    wide.eventually (eventually_gt_atTop 0)] with n h hn
  exact rational (div_pos p hn) h.1 h.2

end
end V88.OrderRate
