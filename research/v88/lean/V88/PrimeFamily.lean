import V88.Charges

/-! A choice of one arbitrary positive rate per finite prime is an actual
AAC weighted family after one normalization, with the original ring
of integers as the auxiliary algebra. -/

open NumberField IsDedekindDomain Real Tensor Finset
open scoped NNReal Classical

noncomputable section

namespace V88.Places

variable {K : Type} [Field K] [NumberField K]
variable (S : Finset (Prime K)) (v : S → ValuedPoint (𝓞 K)) (t : S → ℝ)

def family {D : ℝ} (hd : ∑ p : S, p.val.normalizedLogNorm / t p = D)
    (pos : 0 < D) (rates : ∀ p, 0 < t p) (spec : ∀ p, AtRate (v p) p (t p)) :
    WeightedValuedPoints K where
  ι := S
  O' := 𝓞 K
  valuedPoint := v
  weight p := D⁻¹ * (p.val.normalizedLogNorm / t p)
  massCoeff := D⁻¹
  sum_weight := by rw [← mul_sum,hd,inv_mul_cancel₀ pos.ne']
  product_formula {z y h} ne le size := by
    have old : ∑ p : S, (p : Prime K).normalizedLogNorm * (p.val.ord (z : K) : ℝ) ≤ h := by
      rw [sum_coe_sort S (fun p => p.normalizedLogNorm * (p.ord (z : K) : ℝ))]
      exact Gaussian.Layout.sum_normalizedLogNorm_mul_ord_le ne size
    have good (p : S) : -(t p * (p.val.ord (z : K) : ℝ)) ≤ y p := by
      rw [← Real.exp_le_exp, ← spec p z ne]
      exact le p
    have lower : -(∑ p : S, p.val.normalizedLogNorm * (p.val.ord (z : K) : ℝ)) ≤
        ∑ p : S, p.val.normalizedLogNorm / t p * y p := by
      rw [← sum_neg_distrib]
      refine sum_le_sum fun p _ => ?_
      apply le_trans _ (mul_le_mul_of_nonneg_left (good p)
        (div_pos p.val.normalizedLogNorm_pos (rates p)).le)
      have := rates p
      exact le_of_eq (by field_simp)
    simp only [mul_assoc, ← mul_sum, ← mul_add]
    exact mul_nonneg (inv_nonneg.mpr pos.le) (by linarith)

def single (w : ValuedPoint (𝓞 K)) (tr : Trivial w) (r : ℝ) (hr : 0 ≤ r) :
    WeightedValuedPoints K where
  ι := Unit
  O' := 𝓞 K
  valuedPoint _ := w
  weight _ := 1
  massCoeff := r
  sum_weight := by simp
  product_formula {z y h} ne le size := by
    have yl : (1 : ℝ) ≤ exp (y ()) := by
      have hh : (w.val z : ℝ) ≤ exp (y ()) := le ()
      rwa [tr z ne, NNReal.coe_one] at hh
    have one : 1 ≤ ‖z‖ := one_le_house_of_isIntegral z.isIntegral_coe (by simpa)
    simpa using add_nonneg (one_le_exp_iff.mp yl)
      (mul_nonneg hr (one_le_exp_iff.mp (one.trans size)))

def trivialPoint (K : Type) [Field K] : ValuedPoint (𝓞 K) where
  val := 1
  le_one a := by
    by_cases h : a = 0 <;> simp [h, Valuation.one_apply_of_ne_zero]

omit [NumberField K] in
theorem trivial_ok : Trivial (trivialPoint K) :=
  fun _ ha => Valuation.one_apply_of_ne_zero ha

end V88.Places
