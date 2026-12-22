import V88.ReadBound

/-! A nonsingular target forces injection on both integer cubes.
Column and row budgets may be imposed separately. -/
namespace V88.ReadRank
open Finset Matrix
noncomputable section

variable {X R : Type} [Fintype X] [Fintype R]

def injects (M : Matrix R R ℤ) (b : ℕ) :=
  Function.Injective (fun x : R → Fin (b+1) => M *ᵥ digit x)

theorem one_side [DecidableEq R] (U D : X → ℤ) (L : R → R → X → ℤ) {B b : ℕ}
    (seen : transfers U D (B*b)) (size : ∀ i, magnitude L i ≤ B)
    (det : (eval L D).det ≠ 0) : injects (eval L U) b := by
  intro x y he
  have eq : eval L D *ᵥ digit x = eval L D *ᵥ digit y := by
    funext i
    apply sub_eq_zero.mp
    change act (eval L D) id (digit x) i - act (eval L D) id (digit y) i = 0
    rw [← sub_act,evaluate]
    apply seen
    · rw [Nat.cast_mul]
      exact (control L Function.injective_id _ (digit_bound x y) i).trans
        (mul_le_mul_of_nonneg_right (size i) (by positivity))
    · rw [← evaluate,sub_act]
      exact sub_eq_zero.mpr (congrFun he i)
  have f := mulVec_injective_of_det_ne_zero det eq
  funext j
  apply Fin.ext
  have := congrFun f j
  simpa [digit] using this

def flip (L : R → R → X → ℤ) (i j : R) := L j i

theorem two_sides [DecidableEq R] (U D : X → ℤ) (L : R → R → X → ℤ) {B b : ℕ}
    (seen : transfers U D (B*b)) (size : ∀ i, magnitude L i ≤ B)
    (size' : ∀ i, magnitude (flip L) i ≤ B) (det : (eval L D).det ≠ 0) :
    injects (eval L U) b ∧ injects (eval L U)ᵀ b := by
  refine ⟨one_side U D L seen size det,one_side U D (flip L) seen size' ?_⟩
  change (eval L D)ᵀ.det ≠ 0
  rwa [det_transpose]

end
end V88.ReadRank
