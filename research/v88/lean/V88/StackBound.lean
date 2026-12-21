import V88.RecordInf
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Optimal balancing of two Hilbert-space folds, and the finite
sum error after keeping the same old input in the second block. -/

namespace V88.Records

open Real Finset

noncomputable def softPair (b p q : ℝ) :=
  b * log (exp (p/b) + exp (q/b))

private theorem fold (B b p l : ℝ) (hp : 0 < B) (hb : 0 < b) :
    exp ((p-(B-b)*log (exp (p/B-l)))/b) = exp (p/B-l) * exp (B*l/b) := by
  rw [log_exp, ← exp_add]
  congr 1
  field_simp
  ring

theorem balanced (B b p q : ℝ) (hp : 0 < B) (hb : 0 < b) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α+β=1 ∧
      softPair b (p-(B-b)*log α) (q-(B-b)*log β) = softPair B p q := by
  let l := log (exp (p/B)+exp (q/B))
  have top : exp (p/B-l)+exp (q/B-l)=1 := by
    rw [exp_sub, exp_sub, ← add_div]
    dsimp only [l]
    rw [exp_log (by positivity), div_self (by positivity)]
  refine ⟨_,_,exp_pos _,exp_pos _,top,?_⟩
  unfold softPair
  rw [fold _ _ _ _ hp hb, fold _ _ _ _ hp hb, ← add_mul, top, one_mul, log_exp,
    mul_div_cancel₀ _ hb.ne']

theorem small_tail {B p q C : ℝ} (hb : 0 < B) (d : p-q ≤ C) :
    softPair B p q ≤ q + B * exp (C/B) := by
  have he : exp (p/B)+exp (q/B) = (exp ((p-q)/B)+1)*exp (q/B) := by
    rw [add_mul, one_mul, ← exp_add, ← add_div, sub_add_cancel]
  have hl := log_le_sub_one_of_pos (show 0 < exp ((p-q)/B)+1 by positivity)
  have hr := exp_le_exp.mpr (div_le_div_of_nonneg_right d hb.le)
  unfold softPair
  rw [he, log_mul (by positivity) (exp_pos _).ne', log_exp, mul_add,
    mul_div_cancel₀ _ hb.ne']
  linarith [mul_le_mul_of_nonneg_left (hl.trans (by linarith : exp ((p-q)/B)+1-1 ≤ exp (C/B))) hb.le]

theorem budget {ι : Type} (s : Finset ι) (n T Y r : ι → ℝ)
    (h u z w ε : ℝ) (mass : ∑ i ∈ s, n i = w) (sum_r : ∑ i ∈ s, n i*r i = z)
    (nn : ∀ i ∈ s, 0 ≤ n i)
    (low : ∀ i ∈ s, T i+r i ≤ Y i) (high : ∀ i ∈ s, Y i ≤ T i+r i+ε) :
    let E := ((∑ i ∈ s, n i*(Y i-u))-z) + w*(u-h) - ∑ i ∈ s, n i*(T i-h)
    0 ≤ E ∧ E ≤ w*ε := by
  dsimp only
  rw [← mass, ← sum_r, sum_mul, sum_mul, ← sum_sub_distrib,
      ← sum_add_distrib, ← sum_sub_distrib]
  constructor
  · apply sum_nonneg
    intro i hi
    nlinarith [mul_le_mul_of_nonneg_left (low i hi) (nn i hi)]
  apply sum_le_sum
  intro i hi
  nlinarith [mul_le_mul_of_nonneg_left (high i hi) (nn i hi)]

end V88.Records
