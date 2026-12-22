import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-! A four-by-four negative isometry at every modulus. No square root
of minus one and no inverse of two is required. -/

namespace V88.Hyperbolic

open Matrix

def quat {R : Type*} [CommRing R] (a b c d : R) : Matrix (Fin 4) (Fin 4) R :=
  !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]

theorem gram {R : Type*} [CommRing R] (a b c d : R) :
    (quat a b c d)ᵀ * quat a b c d =
      (a^2 + b^2 + c^2 + d^2) • (1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, quat, Fin.sum_univ_four] <;> ring

theorem four (m : ℕ) [NeZero m] :
    ∃ A : Matrix (Fin 4) (Fin 4) (ZMod m), Aᵀ * A = -1 := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares (m-1)
  have he := congrArg (fun x : ℕ => (x : ZMod m)) (show a^2+b^2+c^2+d^2+1 = m by
    rw [h, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne m))])
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, ZMod.natCast_self] at he
  refine ⟨quat a b c d, ?_⟩
  rw [gram, eq_neg_of_add_eq_zero_left he, neg_one_smul]

theorem binary : (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))ᵀ * 1 = -1 := by
  rw [Matrix.transpose_one, mul_one]
  ext i j
  fin_cases i; fin_cases j
  simp only [Matrix.neg_apply, Matrix.one_apply_eq]
  decide

end V88.Hyperbolic
