import V88.AscentStages

/-! No uniform choice of a maximizing conjugate is required. Each
conjugate of the assembled product has one discounted coordinate. -/
namespace V88.Ascent
open Finset Filter
noncomputable section

variable {X : ℕ → Type} [∀ n, Fintype (X n)] {I R : Type} [Group I] [Fintype I]
  [DecidableEq I] [NormedCommRing R] [NormOneClass R]

omit [Group I] in
theorem one_discount {w δ : ℝ} (p : I → ℝ)
    (bound : ∀ i, p i ≤ w) (i : I) (disc : p i ≤ w-δ) :
    ∑ j, p j ≤ (Fintype.card I : ℝ) * w - δ := by
  have t := sum_le_sum (s := univ.erase i) (fun j _ => bound j)
  have l := sum_erase_add (univ : Finset I) (fun _ => w) (mem_univ i)
  rw [sum_const (s := univ),card_univ,nsmul_eq_mul] at l
  rw [← sum_erase_add univ p (mem_univ i)]
  linarith

theorem simultaneous (D : ∀ n, X n → R) (p : ∀ n, I → (X n → R) → ℝ)
    (w δ : ℕ → ℝ) {B Q : ℝ} (q : 1 ≤ Q) (b : 1 ≤ B)
    (size : ∀ n, (Fintype.card (X n) : ℝ) ≤ Q^n) (small : ∀ n x, ‖D n x‖ ≤ 1)
    (can : available D (fun i n u =>
      (∀ j, p n j u ≤ w n) ∧ p n i⁻¹ u ≤ w n - δ n)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop, ∃ f : I → X n → R,
      (∀ i x, ‖f i x‖ ≤ M^n) ∧ sees (B^n) (tensor f) (tensor (fun _ : I => D n)) ∧
      ∀ j, ∑ i, p n j (f i) ≤ (Fintype.card I : ℝ) * w n - δ n := by
  obtain ⟨M,hm,sys⟩ := staged D _ q b size can small
  refine ⟨M,hm,?_⟩
  filter_upwards [sys] with n h
  obtain ⟨f,good,hf,test⟩ := h
  refine ⟨f,hf,test,fun j => one_discount _ (fun i => (good i).1 j) j⁻¹ ?_⟩
  simpa only [inv_inv] using (good j⁻¹).2

end
end V88.Ascent
