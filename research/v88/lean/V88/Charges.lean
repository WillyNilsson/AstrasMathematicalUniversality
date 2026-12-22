import V88.SmallIdeal
import V88.Center

/-! The scalar inequality in WeightedValuedPoints forces a sharp, separate
cap for each finite place, including the sum of all coincident rates. -/

open NumberField IsDedekindDomain Real Tensor Finset
open scoped NNReal Classical

noncomputable section

namespace V88.Places

variable {K : Type} [Field K] [NumberField K] (W : WeightedValuedPoints K)

def base (i : W.ι) : ValuedPoint (𝓞 K) where
  val := (W.valuedPoint i).val.comap (algebraMap (𝓞 K) W.O')
  le_one _ := (W.valuedPoint i).le_one _

theorem scalar {z : 𝓞 K} (nz : z ≠ 0) {h : ℝ} (hz : ‖z‖ ≤ exp h)
    (y : W.ι → ℝ) (hy : ∀ i, ((base W i).val z : ℝ) ≤ exp (y i)) :
    0 ≤ ∑ i, W.weight i * y i + W.massCoeff * h :=
  W.product_formula nz hy hz

private theorem unit {h : ℝ} (hh : 0 ≤ h) (y : W.ι → ℝ) (hy : ∀ i, 0 ≤ y i) :
    0 ≤ ∑ i, W.weight i * y i + W.massCoeff * h := by
  apply scalar W one_ne_zero ((ValuedSeminormedRing.norm_one_le (K := 𝓞 K)).trans (one_le_exp hh))
  intro i
  rw [map_one, NNReal.coe_one]
  exact one_le_exp (hy i)

theorem weight (i : W.ι) : 0 ≤ W.weight i := by
  have h := unit W (le_refl 0) (fun j => if i = j then 1 else 0)
    (fun _ => by split <;> simp)
  simpa [mul_ite] using h

theorem mass : 0 ≤ W.massCoeff := by
  simpa using unit W (by norm_num : (0 : ℝ) ≤ 1) (fun _ => 0) (fun _ => le_rfl)

theorem faithful (i : W.ι) (hi : 0 < W.weight i) (a : 𝓞 K) (ha : a ≠ 0) :
    (base W i).val a ≠ 0 := by
  intro bad
  let c := (-1-W.massCoeff * log ‖a‖) / W.weight i
  have h := scalar W ha (le_exp_log _) (fun j => if i = j then c else 0) (by
    intro j
    by_cases h : i = j
    · subst j
      simp [bad, exp_nonneg]
    · simp only [ite_eq_right h, exp_zero]
      exact_mod_cast (base W j).le_one a)
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true] at h
  have eq : W.weight i * c = -1-W.massCoeff * log ‖a‖ := by
    exact mul_div_cancel₀ _ hi.ne'
  linarith

theorem cap (p : Prime K) (J : Finset W.ι) (t : W.ι → ℝ)
    (ht : ∀ i ∈ J, 0 ≤ t i) (atp : ∀ i ∈ J, AtRate (base W i) p (t i)) :
    ∑ i ∈ J, W.weight i * t i ≤ W.massCoeff * p.normalizedLogNorm := by
  obtain ⟨C, hC⟩ := small_scalar p
  have bound (m : ℕ) :
      (m : ℝ) * ((∑ i ∈ J, W.weight i * t i) - W.massCoeff * p.normalizedLogNorm)
        ≤ W.massCoeff * C := by
    obtain ⟨z,ne,ord,norm⟩ := hC m
    let y := fun i => if i ∈ J then -(t i * (m : ℝ)) else 0
    have test := scalar W ne norm y (by
      intro i
      by_cases h : i ∈ J
      · dsimp [y]
        rw [ite_eq_left h, atp i h z ne, exp_le_exp, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast ord) (ht i h)
      · simp only [y, ite_eq_right h, exp_zero]
        exact_mod_cast (base W i).le_one z)
    have calc_sum : ∑ i, W.weight i * y i = -((∑ i ∈ J, W.weight i * t i) * m) := by
      simp only [y, mul_ite, mul_zero, ← sum_filter, mul_neg, ← mul_assoc, sum_neg_distrib,
        ← sum_mul]
      simp
    rw [calc_sum] at test
    linarith
  by_contra! h
  obtain ⟨m, hm⟩ := exists_nat_gt
    (W.massCoeff * C / ((∑ i ∈ J, W.weight i * t i) - W.massCoeff * p.normalizedLogNorm))
  exact (not_lt.mpr (bound m)) ((div_lt_iff₀ (sub_pos.mpr h)).mp hm)

end V88.Places
