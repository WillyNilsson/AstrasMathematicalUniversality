import V88.TileBoard
import Mathlib.Algebra.Order.AbsoluteValue.Basic

/-! Bound the very same truncation at a different absolute value.
Taking absolute values at the leaves majorizes every coefficient. -/
namespace V88.Tile
open Finset Polynomial
noncomputable section

variable {I A : Type} [CommRing A]

theorem majorant (α : AbsoluteValue A ℝ) (U E : I → A) (h j : ℕ) (x : Block I h) :
    α (term U E h j x) ≤ term (α ∘ U) (α ∘ E) h j x := by
  induction h generalizing j with
  | zero =>
    simp only [term,word,coeff_add,coeff_C,coeff_C_mul_X]
    rcases j with _|_|j <;> simp <;> exact le_rfl
  | succ h ih =>
    rw [split,split,Finset.sum_apply,Finset.sum_apply]
    refine le_trans (α.sum_le _ _) (sum_le_sum (fun z _ => ?_))
    simp only [join,AbsoluteValue.map_mul]
    exact mul_le_mul (ih z.1 x.1) (ih z.2 x.2)
      (α.nonneg _) ((α.nonneg _).trans (ih _ _))

theorem body_bound (Y : I → ℝ) {M : ℝ} (hy : ∀ i, 0 ≤ Y i ∧ Y i ≤ M)
    (h : ℕ) (x : Block I h) : 0 ≤ body Y h x ∧ body Y h x ≤ M^(2^h) := by
  induction h with
  | zero => simpa [body] using hy x
  | succ h ih =>
    rw [body,pow_succ,mul_two,pow_add]
    exact ⟨mul_nonneg (ih _).1 (ih _).1,mul_le_mul (ih _).2 (ih _).2
      (ih _).1 ((ih x.1).1.trans (ih x.1).2)⟩

theorem house (α : AbsoluteValue A ℝ) (U E : I → A) {M : ℝ}
    (hy : ∀ i, α (U i)+α (E i) ≤ M)
    (h j : ℕ) (x : Block I h) : α (cut U E h j x) ≤ M^(2^h) := by
  let f := α ∘ U
  let g := α ∘ E
  let n := 2^h+j+1
  have sm : (word f g h x).natDegree < n :=
    (size f g h x).trans_lt (by unfold n;omega)
  have bd := (body_bound (f+g) (M := M)
    (fun i => ⟨add_nonneg (α.nonneg _) (α.nonneg _),hy i⟩) h x).2
  rw [← full,eval_eq_sum_range' sm] at bd
  simp only [one_pow,mul_one] at bd
  rw [cut,Finset.sum_apply]
  refine le_trans (α.sum_le _ _) (le_trans ?_ bd)
  refine le_trans (sum_le_sum fun i _ => majorant α U E h i x)
    (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => ?_))
  · exact range_mono (Nat.add_le_add_right (Nat.le_add_left _ _) 1)
  exact (α.nonneg _).trans (majorant α U E h i x)

end
end V88.Tile
