import V88.FirstTest

/-! A single choice controls the sum over all selected words
from separate second-moment estimates. Words can be dependent. -/
namespace V88.ReverseCut
open Finset
noncomputable section

variable {Ω U : Type} [Fintype Ω] [Nonempty Ω]

omit [Nonempty Ω] in
theorem mean {f : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : (∑ i, f i ^ 2) ≤ Fintype.card Ω * a ^ 2) :
    (∑ i, f i) ≤ Fintype.card Ω * a := by
  have t := univ.sum_mul_sq_le_sq_mul_sq (fun _ : Ω => (1 : ℝ)) f
  simp only [one_pow,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at t
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Nat.cast_nonneg _) ha)
    (t.trans ?_)
  rw [mul_pow,sq (Fintype.card Ω : ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem realize (S : Finset U) (v : U → ℝ) (cost : U → Ω → ℝ)
    (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i ∈ S, (∑ j, cost i j ^ 2) ≤ Fintype.card Ω * v i ^ 2) :
    ∃ j, (∑ i ∈ S, cost i j) ≤ ∑ i ∈ S, v i := by
  have ht : (∑ j, ∑ i ∈ S, cost i j) ≤ ∑ _j : Ω, ∑ i ∈ S, v i := by
    rw [sum_comm,sum_const,card_univ,nsmul_eq_mul,mul_sum]
    exact sum_le_sum (fun i hi => mean (hv i) (h i hi))
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty ht
  exact ⟨j,hj⟩

theorem realization {I : Type} [Fintype I] [DecidableEq I]
    (u : Fin 3 → ℝ) (hu : ∀ i, 0 ≤ u i) (cost : (I → Fin 3) → Ω → ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ w, (∑ j, cost w j ^ 2) ≤ Fintype.card Ω * (B*mass u w)^2)
    (a b : ℝ) {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    ∃ j, (∑ w ∈ few I a b, cost w j) ≤ B*(factor u a b x y)^Fintype.card I := by
  obtain ⟨j,hj⟩ := realize (few I a b) (fun w => B*mass u w) cost
    (fun w => mul_nonneg hB (mass_nn u hu w)) (fun w _ => h w)
  rw [← mul_sum] at hj
  exact ⟨j,hj.trans (mul_le_mul_of_nonneg_left (upper_few I u hu a b hx hy) hB)⟩

end
end V88.ReverseCut
