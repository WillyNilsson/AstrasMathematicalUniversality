import V88.UnitChoice

/-! The two crossing pairs share an alphabet, flattened in matching order. -/
namespace V88.UnitRow
open Finset
open scoped RealInnerProductSpace
noncomputable section

abbrev Four (A : Type) := (A × A) × (A × A)
def cross (A : Type) [DecidableEq A] (x : Four A) : ℤ := if x.1 = x.2 then 1 else 0

variable (A : Type) [DecidableEq A] [Fintype A]

theorem cross_norm : ‖vec (cross A)‖ = (Fintype.card A:ℝ) := by
  have sq : ‖vec (cross A)‖ ^ 2 = (Fintype.card A:ℝ)^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_value]
    simp [dotProduct,Fintype.sum_prod_type,cross,sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp sq

theorem square [Nonempty A] (u : Four A → ℤ) :
    (∃ h : Four A → ℤ, ‖vec h‖ ≤ 128*(Fintype.card A:ℝ)^23 ∧ h ⬝ᵥ u = 0 ∧
      h ⬝ᵥ cross A = 1) ∨
    (∃ c : ℚ, ∃ z : Four A → ℤ, 0 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1 ∧
      ‖vec (cross A) - (2:ℝ) • ((c:ℝ) • vec u + vec z)‖ < 2*(Fintype.card A:ℝ)/3) := by
  apply choice _ _ (by positivity) _ (cross_norm A)
  simp [Four]
  ring

end
end V88.UnitRow
