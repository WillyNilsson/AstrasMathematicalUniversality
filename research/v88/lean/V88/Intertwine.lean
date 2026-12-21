import V88.BinaryForms
import Mathlib.Tactic.Linarith

/-! Simultaneous diagonal blocks of the horizontally composed operator. -/

noncomputable section

open Polynomial

namespace V88.Fusion

theorem upper (m u : ℚ) (i j k : Bool) (g : Form) :
    star m u i j (grad m g) k = C (u+m) * grad m (entry (m+1) u i j g) k := by
  cases i <;> cases j <;> cases k <;>
    simp [star, aux, entry, grad, diff, derivative_mul] <;> ring

theorem lower (m u : ℚ) (i j : Bool) (f : Pair) :
    curl m (star m u i j f) = C (u+m+1) * entry (m-1) u i j (curl m f) := by
  cases i <;> cases j <;>
    simp [star, aux, entry, curl, diff, derivative_mul] <;> ring

/-- The nonzero scalar multiples in the two identities above do not
depend on the four choices of matrix entry. -/
theorem half (m : ℕ) :
    ((-1/2:ℚ)+m) ≠ 0 ∧ ((-1/2:ℚ)+m+1) ≠ 0 := by
  cases m with
  | zero => norm_num
  | succ m =>
    have h : (0:ℚ) ≤ m := Nat.cast_nonneg _
    rw [Nat.cast_succ]
    constructor <;> linarith

end V88.Fusion
