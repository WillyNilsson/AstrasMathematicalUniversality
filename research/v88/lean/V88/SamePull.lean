import V88.SameSymm
import V88.ReadInterval

/-! Replacing one factor costs only the product of the other actual
heights, with no dimension penalty in the row sum norm. -/
namespace V88.Repeat
open Finset Ascent ReadRank
noncomputable section

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]

theorem pull_mass (i : I) (h : (I → X) → ℤ) (f : I → X → ℤ)
    (M : I → ℕ) (height : ∀ j, j ≠ i → ∀ x, |f j x| ≤ M j) :
    mass (pull i h f) ≤ mass h * ((∏ j ∈ univ.erase i, M j:ℕ):ℤ) := by
  unfold pull mass
  refine (sum_le_sum (s := univ) (fun x _ => abs_sum_le_sum_abs
    (fun v : I → X => if v i = x then h v * ∏ j ∈ univ.erase i, f j (v j) else 0)
    univ)).trans ?_
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro v _
  rw [sum_eq_single (v i)]
  · rw [ite_eq_left rfl,abs_mul,Finset.abs_prod,Nat.cast_prod]
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun j hj => height j (mem_erase.mp hj).1 (v j))) (abs_nonneg _)
  · intro j _ ne
    simp [Ne.symm ne]
  · simp

theorem replace {T : ℕ} (i : I) (f g : I → X → ℤ)
    (agree : ∀ j, j ≠ i → f j = g j) (M : I → ℕ)
    (height : ∀ j, j ≠ i → ∀ x, |f j x| ≤ M j)
    (step : transfers (g i) (f i) (T*∏ j ∈ univ.erase i, M j))
    (D : (I → X) → ℤ) (old : transfers (tensor f) D T) :
    transfers (tensor g) D T := by
  intro h small kill
  apply old h small
  have sm := (pull_mass i h f M height).trans (mul_le_mul_of_nonneg_right
    (show mass h ≤ (T:ℤ) from small) (by positivity))
  have ok := step (pull i h f) (by rw [Nat.cast_mul]; exact sm)
  rwa [contraction i h f g agree,contraction i h f f (fun _ _ => rfl),imp_iff_right kill] at ok

end
end V88.Repeat
