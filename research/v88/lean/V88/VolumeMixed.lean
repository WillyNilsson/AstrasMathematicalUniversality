import V88.VolumeHadamard

/-! A nonzero mixed determinant takes at most rank A rows from A. -/
namespace V88.Volume
open Finset Matrix Submodule
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

def mixed (A E : Matrix X X ℝ) (s : Finset X) : Matrix X X ℝ :=
  Matrix.of (s.piecewise A E)

theorem split_det (A E : Matrix X X ℝ) :
    (A+E).det = ∑ s : Finset X, (mixed A E s).det := by
  exact (Matrix.detRowAlternating (n := X) (R := ℝ)).toMultilinearMap.map_add_univ A E

theorem mixed_rank (A E : Matrix X X ℝ) (s : Finset X) (h : (mixed A E s).det ≠ 0) :
    s.card ≤ A.rank := by
  let f : s → X → ℝ := (mixed A E s).row ∘ Subtype.val
  have hi : LinearIndependent ℝ f :=
    (Matrix.linearIndependent_rows_of_det_ne_zero h).comp _ Subtype.val_injective
  have hs : Set.range f ⊆ Set.range A.row := by
    rintro _ ⟨i,rfl⟩
    refine ⟨i.val,?_⟩
    change A i.val = s.piecewise A E i.val
    simp [Finset.piecewise,i.property]
  have hx := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) hs)
  rw [A.rank_eq_finrank_span_row]
  rwa [finrank_span_eq_card hi,Fintype.card_coe] at hx

theorem mixed_bound (A E : Matrix X X ℝ) (s : Finset X) (e : X → ℝ)
    (Q : ℝ) (he : ∀ i, 0 ≤ e i) (hQ : 1 ≤ Q)
    (hA : ∀ i j, |A i j| ≤ e i * Q) (hE : ∀ i j, |E i j| ≤ e i) :
    |(mixed A E s).det| ≤ Real.sqrt (Fintype.card X) ^ Fintype.card X *
      ((∏ i, e i)*Q^A.rank) := by
  have hQ0 : 0 ≤ Q := by linarith
  by_cases h : (mixed A E s).det = 0
  · rw [h,abs_zero]
    exact mul_nonneg (by positivity)
      (mul_nonneg (Finset.prod_nonneg (fun i _ => he i)) (by positivity))
  let a (i : X) := e i * (if i ∈ s then Q else 1)
  have hn (i : X) : 0 ≤ a i := by
    apply mul_nonneg (he i)
    split <;> linarith
  have hh (i j : X) : |mixed A E s i j| ≤ a i := by
    by_cases hi : i ∈ s
    · simpa [mixed,Finset.piecewise,a,hi] using hA i j
    · simpa [mixed,Finset.piecewise,a,hi] using hE i j
  apply (hadamard _ a hn hh).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold a
  rw [Finset.prod_mul_distrib,Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_const]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ (mixed_rank A E s h))
    (Finset.prod_nonneg fun i _ => he i)

end
end V88.Volume
