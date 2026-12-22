import V88.ShortMass

/-! Patterns that occur too rarely to give equations have bounded total cost. -/
namespace V88.Short
open Finset
noncomputable section

variable {X P : Type} [Fintype P] [DecidableEq P]

theorem frequent (T : Finset X) (p : X → P) (f : X → ℝ) (d : ℕ) (C : ℝ)
    (hd : 0 < d) (hc : 0 ≤ C) (hsize : 2 * Fintype.card P * (C + 1) ≤ d)
    (hlo : ∀ i ∈ T, -C ≤ f i)
    (heq : ∀ i ∈ T, T.card ≤ d * (T.filter fun j => p j = p i).card → f i = 1) :
    (T.card : ℝ)/2 ≤ ∑ i ∈ T, f i := by
  let A (q : P) := T.filter fun j => p j = q
  have aux (q : P) :
      ∑ i ∈ A q, (d : ℝ) * (1 - f i) ≤ (T.card : ℝ)*(C + 1) := by
    by_cases h : T.card ≤ d * (A q).card
    · have h' (i : X) (hi : i ∈ A q) : (d : ℝ) * (1 - f i) = 0 := by
        obtain ⟨hit,hp⟩ := Finset.mem_filter.mp hi
        rw [heq i hit (by rw [hp]; exact h)]
        ring
      rw [Finset.sum_eq_zero h']
      positivity
    · calc
        _ ≤ ∑ _i ∈ A q, (d : ℝ) * (C + 1) := by
          apply Finset.sum_le_sum
          intro i hi
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [hlo i (Finset.mem_filter.mp hi).1]
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,mul_comm _ (d:ℝ)]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (not_le.mp h).le
  have total := Finset.sum_le_sum (s := (univ : Finset P)) fun q _ => aux q
  unfold A at total
  rw [Finset.sum_fiberwise,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    nsmul_eq_mul,mul_one] at total
  have bound := mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg (α := ℝ) T.card)
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < d by positivity)).mp
  linarith

end
end V88.Short
