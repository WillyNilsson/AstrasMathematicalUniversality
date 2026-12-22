import New.Model.Gaussian.ProductFormula.LocalFunctional

/-! A box in an integral basis detects the exact normalized weight of one
finite place. The error in the logarithmic height is independent of depth. -/

open NumberField IsDedekindDomain Real Module Finset
open scoped Classical NumberField.House

noncomputable section

namespace V88.Places

variable {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K))

private theorem cardinal (m : ℕ) :
    Ideal.absNorm (p.asIdeal ^ m) <
      (⌊exp (m * p.normalizedLogNorm)⌋₊+1) ^ (finrank ℤ (𝓞 K)) := by
  rw [RingOfIntegers.rank, map_pow]
  have pos : 0 < (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
  have pd : 0 < finrank ℚ K := Module.finrank_pos
  have eq : exp (m * p.normalizedLogNorm) ^ (finrank ℚ K) =
      (Ideal.absNorm p.asIdeal : ℝ) ^ m := by
    rw [← Real.exp_nat_mul, HeightOneSpectrum.normalizedLogNorm, HeightOneSpectrum.logNorm]
    have d : (finrank ℚ K : ℝ) ≠ 0 := by positivity
    rw [show (finrank ℚ K : ℝ) * (m * (log (Ideal.absNorm p.asIdeal) / finrank ℚ K)) =
      (m : ℝ) * log (Ideal.absNorm p.asIdeal) by field_simp,
      Real.exp_nat_mul, Real.exp_log pos]
  have h := pow_lt_pow_left₀ (Nat.lt_floor_add_one (exp (m * p.normalizedLogNorm)))
    (exp_nonneg _) pd.ne'
  rw [eq] at h
  exact_mod_cast h

private theorem box {m : ℕ} (R : ℕ) (large : Ideal.absNorm (p.asIdeal ^ m) <
    (R+1) ^ (finrank ℤ (𝓞 K))) :
    ∃ x : 𝓞 K, x ≠ 0 ∧ x ∈ p.asIdeal ^ m ∧
      ‖x‖ ≤ 2 * R * ∑ i, ‖finBasis ℤ (𝓞 K) i‖ := by
  let I := p.asIdeal ^ m
  let _ : Finite (𝓞 K ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp (by
    simp [I, p.ne_bot])
  let _ := Fintype.ofFinite (𝓞 K ⧸ I)
  let d := finrank ℤ (𝓞 K)
  let b := finBasis ℤ (𝓞 K)
  let a (f : Fin d → Fin (R+1)) := ∑ i, (f i).val • b i
  have bound (f) : ‖a f‖ ≤ R * ∑ i, ‖b i‖ := by
    unfold a
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => norm_nsmul_le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (f i).isLt)
        (norm_nonneg _))
  have card : Fintype.card (𝓞 K ⧸ I) < Fintype.card (Fin d → Fin (R+1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      ← Ideal.absNorm_eq_natCard]
    exact large
  obtain ⟨f,g,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun f => Ideal.Quotient.mk I (a f)) card
  have inj : a f ≠ a g := by
    intro same
    have e : ∑ i, ((f i).val : ℤ) • b i = ∑ i, ((g i).val : ℤ) • b i := by
      simpa only [natCast_zsmul] using same
    have h := Fintype.linearIndependent_iffₛ.mp b.linearIndependent _ _ e
    exact ne (funext fun i => Fin.ext (by exact_mod_cast h i))
  refine ⟨a f - a g, sub_ne_zero.mpr inj, Ideal.Quotient.eq.mp eq, ?_⟩
  apply (norm_sub_le _ _).trans
  change _ ≤ 2 * R * ∑ i, ‖b i‖
  linarith [bound f, bound g]

theorem small_scalar :
    ∃ C : ℝ, ∀ m : ℕ, ∃ x : 𝓞 K, x ≠ 0 ∧ (m : ℤ) ≤ p.ord (x : K) ∧
      ‖x‖ ≤ exp (C + m * p.normalizedLogNorm) := by
  let A := ∑ i, ‖finBasis ℤ (𝓞 K) i‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨log (1 + 2*A), fun m => ?_⟩
  obtain ⟨x,nx,hx,bx⟩ := box p _ (cardinal p m)
  refine ⟨x,nx,(p.le_ord_iff_mem_pow nx).mpr hx,bx.trans ?_⟩
  rw [exp_add, exp_log (by positivity)]
  let E := exp (m * p.normalizedLogNorm)
  change 2 * (⌊E⌋₊ : ℝ) * A ≤ (1 + 2*A) * E
  have he : 0 ≤ E := exp_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right (Nat.floor_le he) hA]

end V88.Places
