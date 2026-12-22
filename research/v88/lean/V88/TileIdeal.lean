import V88.TilePoly

/-! Precision of the low-degree part over any commutative ring.
The ideal can be a power of the chosen prime. -/
namespace V88.Tile
open Finset Polynomial
noncomputable section

variable {I A : Type} [CommRing A] (U E : I → A)
    {J : Ideal A} (errors : ∀ x, E x ∈ J)
include errors

theorem order (h j : ℕ) (x : Block I h) : term U E h j x ∈ J^j := by
  induction h generalizing j with
  | zero =>
    simp only [term,word,coeff_add,coeff_C,coeff_C_mul_X]
    rcases j with _|_|j
    · simp
    · simpa using errors x
    · simp
  | succ h ih =>
    rw [split,Finset.sum_apply]
    apply Submodule.sum_mem
    intro z hz
    have e : z.1+z.2 = j := mem_antidiagonal.mp hz
    rw [← e,pow_add]
    exact Ideal.mul_mem_mul (ih z.1 x.1) (ih z.2 x.2)

theorem precision (h k : ℕ) (x : Block I h) :
    body (U+E) h x - cut U E h k x ∈ J^(k+1) := by
  let m := 2^h + k + 1
  have small : (word U E h x).natDegree < m :=
    (size U E h x).trans_lt (by unfold m; omega)
  rw [← full,eval_eq_sum_range' small]
  simp only [one_pow,mul_one,cut,Finset.sum_apply,term]
  rw [← sum_range_add_sum_Ico (f := fun i => (word U E h x).coeff i)
    (show k+1 ≤ m by exact Nat.add_le_add_right (Nat.le_add_left _ _) 1),add_sub_cancel_left]
  refine Submodule.sum_mem _ (fun j hj => ?_)
  exact Ideal.pow_le_pow_right (mem_Ico.mp hj).1 (order U E errors h j x)

end
end V88.Tile
