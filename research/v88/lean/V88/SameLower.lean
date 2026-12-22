import V88.SamePrefix

/-! A coordinate equal to one on the target pads all lower degrees,
including when that coordinate vanishes on the candidate. -/
namespace V88.Repeat
open Finset Ascent ReadRank
noncomputable section

variable {X : Type} [Fintype X] {n T : ℕ}

section
variable [DecidableEq X]

def pad (x : X) (h : (Fin n → X) → ℤ) (v : Fin (n+1) → X) :=
  if v 0 = x then h (Fin.tail v) else 0

theorem pad_norm (x : X) (h : (Fin n → X) → ℤ) :
    mass (pad x h) = mass h := by
  unfold mass
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp,Fintype.sum_prod_type]
  simp [pad,Fin.consEquiv,apply_ite abs]

theorem pad_value (x : X) (h : (Fin n → X) → ℤ) (Y : X → ℤ) :
    pad x h ⬝ᵥ pure (n+1) Y = Y x * (h ⬝ᵥ pure n Y) := by
  unfold dotProduct
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp,Fintype.sum_prod_type]
  rw [sum_eq_single x]
  · simp [pad,Fin.consEquiv,pure,tensor,Fin.prod_univ_succ,mul_sum,mul_left_comm]
  · intro j _ ne
    simp [pad,Fin.consEquiv,ne]
  · simp

end

theorem lower (S D : X → ℤ) {x : X} (one : D x = 1)
    (test : transfers (pure n S) (pure n D) T) (d : ℕ) (le : d ≤ n) :
    transfers (pure d S) (pure d D) T := by
  classical
  induction le with
  | refl => exact test
  | @step n _ ih =>
    apply ih
    intro h small kill
    have size : mass (pad x h) ≤ T := (pad_norm x h).trans_le small
    have k : pad x h ⬝ᵥ pure (n+1) S = 0 := by rw [pad_value,kill,mul_zero]
    have e := test _ size k
    rwa [pad_value,one,one_mul] at e

end
end V88.Repeat
