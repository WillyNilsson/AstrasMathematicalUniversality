import V88.RankTail
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A small collection of simultaneous eigenchannels can change
with a parameter. This gives a logarithmic rank budget and, when the
coefficient is too small, contradicts every additive constant. -/
namespace V88.Paired
open Real Finset
noncomputable section

theorem thin {x : ℝ} (pos : 0 ≤ x) (small : x ≤ 1/2) :
    log (1/(1-x)) ≤ 2*x := by
  have h : 0 < 1-x := by linarith
  apply le_trans (log_le_sub_one_of_pos (by positivity : 0 < 1/(1-x)))
  rw [sub_le_iff_le_add,div_le_iff₀ h]
  nlinarith

theorem sparse {ι : Type} (I : Finset ι) (w r : ι → ℝ) (e T : ℝ)
    (ht : 0 ≤ T)
    (hb : ∀ i ∈ I, 0 ≤ r i ∧ r i ≤ T)
    (hm : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ 1/2)
    (cap : ∑ i ∈ I, w i ≤ e) :
    ∑ i ∈ I, log (1/(1-w i))*r i ≤ 2*e*T := by
  calc
    _ ≤ ∑ i ∈ I, 2*w i*T := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hl,hu⟩ := hm i hi
      exact mul_le_mul (thin hl hu) (hb i hi).2 (hb i hi).1 (by positivity)
    _ = 2*(∑ i ∈ I, w i)*T := by rw [← sum_mul,← mul_sum]
    _ ≤ 2*e*T := by gcongr

theorem no_constant (r h : ℕ → ℝ) (a b C D q : ℝ)
    (high : ∀ k : ℕ, a*k - D ≤ h k) (low : ∀ k : ℕ, r k ≤ C + b*k)
    (pos : 0 ≤ q) (gap : q*b < a) :
    ¬ ∃ U : ℝ, ∀ k, h k ≤ U + q*r k := by
  rintro ⟨U,hu⟩
  obtain ⟨k,hk⟩ := exists_nat_gt ((D+U+q*C)/(a-q*b))
  have he := (div_lt_iff₀ (sub_pos.mpr gap)).mp hk
  linarith [high k,hu k,mul_le_mul_of_nonneg_left (low k) pos]

end
end V88.Paired
