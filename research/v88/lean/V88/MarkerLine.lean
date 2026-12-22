import V88.MarkerBox

/-! A directed switch between two affine functions can occur
only once along their direction of largest coefficient difference. -/
namespace V88.Marker
open Finset
noncomputable section

variable {I Z : Type*} [Fintype I] {L : ℕ}

def line (b : Z → ℝ) (s : Z → I → ℝ) (p : Z) (x : I → Fin L) :=
  b p+∑ i, (x i).val*s p i

def switch (b : Z → ℝ) (s : Z → I → ℝ) (p q : Z) (i : I) (x : I → Fin L) :=
  line b s p x ≤ line b s q x ∧ line b s q x-line b s p x < s p i-s q i

theorem single (b : Z → ℝ) (s : Z → I → ℝ) (p : Z) {x y : I → Fin L} {i : I}
    (eq : ∀ j, j ≠ i → x j = y j) :
    line b s p y-line b s p x = ((y i).val-(x i).val : ℝ)*s p i := by
  unfold line
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib,sum_eq_single i,sub_mul]
  · intro j _ hj
    rw [eq j hj,sub_self]
  · simp

theorem unique {b : Z → ℝ} {s : Z → I → ℝ} {p q : Z} {i : I} {x y : I → Fin L}
    (hx : switch b s p q i x) (hy : switch b s p q i y)
    (eq : ∀ j, j ≠ i → x j = y j) : x = y := by
  have cmp (x y : I → Fin L) (hx : switch b s p q i x) (hy : switch b s p q i y)
      (eq : ∀ j, j ≠ i → x j = y j) : y i ≤ x i := by
    by_contra! h
    have e : (1:ℝ) ≤ (y i).val-(x i).val := by
      have t : (x i).val+1 ≤ (y i).val := Nat.succ_le_of_lt h
      rw [le_sub_iff_add_le,add_comm]
      exact_mod_cast t
    have u := mul_le_mul_of_nonneg_right e
      ((sub_nonneg.mpr hx.1).trans hx.2.le)
    linarith only [u,hx.2,hy.1,single b s p eq,single b s q eq]
  funext j
  by_cases e : j = i
  · subst j
    exact le_antisymm (cmp y x hy hx (fun j hj => (eq j hj).symm)) (cmp x y hx hy eq)
  · exact eq j e

end
end V88.Marker
