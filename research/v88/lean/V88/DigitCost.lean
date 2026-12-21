import V88.BestScore
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A coordinate word with chosen basis costs cannot be improved
precisely when each generator pays its coordinate cost. -/
namespace V88.Charges
open Finset

variable {p : ℕ} {I : Type} [Fintype I] (w : I → ℕ)

def digits (w : I → ℕ) (x : I → ZMod p) := ∑ i, (x i).val * w i

theorem digits_law : legal 0 (digits (p:=p) w) := by
  refine ⟨by simp [digits],?_⟩
  intro x y
  unfold join
  refine le_trans ?_ (le_max_right _ _)
  rw [Nat.sub_zero]
  unfold digits
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (ZMod.val_add_le _ _)

variable {J : Type} (g : J → I → ZMod p) (b : J → ℕ)

theorem no_shortcut (h : covers g) (f : ∀ x, level 0 g b x ≤ digits w x) :
    level 0 g b = digits w ↔ ∀ i, digits w (g i) ≤ b i := by
  constructor
  · intro eq i
    rw [← eq]
    exact base 0 g b i
  intro pays
  exact funext fun x => le_antisymm (f x) (greatest 0 g b h (digits_law w) pays x)

theorem index_zero [NeZero p] [DecidableEq I] (f : ∀ x, level 0 g b x ≤ digits w x) :
    (∑ x, (digits w x - level 0 g b x)) = 0 ↔ level 0 g b = digits w := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h
    exact funext fun x => le_antisymm (f x) (Nat.le_of_sub_eq_zero (h x (mem_univ x)))
  intro e x _
  rw [e,Nat.sub_self]

end V88.Charges
