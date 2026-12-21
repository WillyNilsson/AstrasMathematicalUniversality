import V88.Carry

/-!
Comparison from two errors, after clearing denominators. The alphabets
are allowed to vary. Each local power test is at one fixed tensor.
-/

open Filter Real
open scoped Classical

noncomputable section

namespace V88.Retain

/-- S is the demand at length n. The principal part is A divided by 2^h,
and the integral high error is 2^c times Z. No separate bound is needed
on the size of Z or on the numerator A. -/
def Data (s u : ℝ) (b k n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P : Costs I) (S Z A : I → ℤ) (h c : ℕ),
    Hypotheses P height ∧ n ≤ h ∧ h+c ≤ b*n ∧ (k+2)*n ≤ c ∧
    mass S ≤ (2:ℝ)^(k*n) ∧ mass (low h c S Z A) ≤ (2:ℝ)^(h-n) ∧
    s^n ≤ P.r S ∧ P.r A ≤ u^n

theorem data_bound {s u : ℝ} {b k n : ℕ} (hn : 0 < n) (hb : 0 < b)
    (test : Data s u b k n) :
    ((2:ℝ)^(1/(b:ℝ))-1)*s^n ≤ 4*u^n := by
  obtain ⟨I, inst, P, S, Z, A, h, c, H, hlo, hhi, deep, coeff, err, hs, hu⟩ := test
  have hh := carry P H S Z A n b k h c hn hb hlo hhi deep coeff err
  have hd := sub_nonneg.mpr (Real.one_le_rpow (x := 2) (z := 1/(b:ℝ))
    (by norm_num) (by positivity))
  exact (mul_le_mul_of_nonneg_left hs hd).trans
    (hh.trans (mul_le_mul_of_nonneg_left hu (by norm_num)))

/-- A fixed denominator growth rate for each slack gives order preservation.
There is no uniform starting power, either in the data or in PowerTest. -/
theorem monotone {s t : ℝ} (ht : 0 ≤ t)
    (test : ∀ u : ℝ, t < u → ∃ b k : ℕ, 0 < b ∧ ∃ᶠ n in atTop, Data s u b k n) :
    s ≤ t := by
  by_contra! h
  obtain ⟨u, htu, hus⟩ := exists_between h
  have hu : 0 < u := lt_of_le_of_lt ht htu
  obtain ⟨b, k, hb, hdata⟩ := test u htu
  let d := (2:ℝ)^(1/(b:ℝ))-1
  have hd : 0 < d := sub_pos.mpr (by
    rw [← Real.rpow_zero 2]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by positivity))
  have hg := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hu).mpr hus)
  obtain ⟨n, hn, h0, hbig⟩ := (hdata.and_eventually
    ((eventually_gt_atTop 0).and (hg.eventually (eventually_gt_atTop (4/d))))).exists
  have hh := data_bound h0 hb hn
  change 4/d < (s/u)^n at hbig
  rw [div_pow] at hbig
  have ht' := (div_lt_div_iff₀ hd (pow_pos hu n)).mp hbig
  rw [mul_comm (s^n)] at ht'
  exact (not_lt_of_ge hh) ht'

end V88.Retain
