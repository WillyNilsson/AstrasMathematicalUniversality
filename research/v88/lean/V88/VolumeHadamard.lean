import V88.VolumePivot

/-! Hadamard's determinant inequality from orthogonal row updates. -/
namespace V88.Volume
open Finset Matrix ExactSupport
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

theorem gram (A : Matrix X X ℝ) (h : ∀ i j, i ≠ j → dot (A i) (A j) = 0) :
    A.det ^ 2 = ∏ i, dot (A i) (A i) := by
  have he : A * Aᵀ = Matrix.diagonal (fun i => dot (A i) (A i)) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp [dot]
    · rw [ite_eq_right hij]
      exact h i j hij
  rw [← Matrix.det_diagonal,← he,Matrix.det_mul,Matrix.det_transpose,sq]

theorem hadamard_aux (A : Matrix X X ℝ) (s : Finset X)
    (h : ∀ i ∉ s, ∀ j, i ≠ j → dot (A i) (A j) = 0) :
    A.det ^ 2 ≤ ∏ i, dot (A i) (A i) := by
  induction s using Finset.induction_on generalizing A with
  | empty => exact (gram A (fun i => h i (Finset.notMem_empty _))).le
  | @insert i s hi ih =>
    let B := project A s i
    have hh (j : X) (hj : j ∉ s) (k : X) (hne : j ≠ k) : dot (B j) (B k) = 0 := by
      unfold B
      rw [proj_row,proj_row,ite_eq_right hj]
      split
      · rename_i hk
        by_cases hji : j = i
        · subst j
          rw [dot_symm,dot_same]
        · have ho := h j (by simp [hj,hji])
          rw [dot_symm,dot_left,dot_symm _ (A j),ho k hne,dot_symm _ (A j),ho i hji]
          ring
      · rename_i hk
        by_cases hji : j = i
        · subst j
          rw [dot_symm]
          exact h k (by simp [hk,Ne.symm hne]) i (Ne.symm hne)
        · exact h j (by simp [hj,hji]) k hne
    rw [← proj_det A s i hi]
    apply (ih B hh).trans
    apply Finset.prod_le_prod₀
    · intro j _
      rw [dot_self]
      positivity
    · exact fun j _ => proj_norm A s i j

theorem hadamard (A : Matrix X X ℝ) (f : X → ℝ)
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i j, |A i j| ≤ f i) :
    |A.det| ≤ (Real.sqrt (Fintype.card X))^Fintype.card X * ∏ i, f i := by
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => hf i)))
  rw [sq_abs,mul_pow,← pow_mul,mul_comm _ 2,pow_mul,Real.sq_sqrt (by positivity),
    ← Finset.prod_pow]
  apply (hadamard_aux A univ (by simp)).trans
  rw [← Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro j _
    rw [dot_self]
    positivity
  intro i _
  rw [dot_self,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _

end
end V88.Volume
