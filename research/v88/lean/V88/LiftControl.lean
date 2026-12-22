import V88.LiftFuse

/-! A test model using bivariate polynomials with nonnegative
coefficients. The invariant tests can all hold while an ordered
extension fails. This is not a counterexample among tensor flats. -/
namespace V88.LiftOrder
open Finset
noncomputable section

def mon (x y : ℝ) (i j : ℕ) := x^i * y^j

theorem swap_bound (i j : ℕ) :
    2 * mon 4 4 i j ≤ mon 2 8 i j + mon 8 2 i j := by
  let a := mon 2 8 i j
  let b := mon 8 2 i j
  let c := mon 4 4 i j
  have eq : a*b = c^2 := by
    unfold a b c mon
    rw [mul_mul_mul_comm,← mul_pow,← mul_pow,mul_pow _ _ 2,← pow_mul,← pow_mul]
    rw [Nat.mul_comm i,Nat.mul_comm j,pow_mul,pow_mul]
    norm_num
  have na : 0 ≤ a := by unfold a mon; positivity
  have nb : 0 ≤ b := by unfold b mon; positivity
  change 2*c ≤ a+b
  apply le_of_sq_le_sq _ (add_nonneg na nb)
  nlinarith [sq_nonneg (a-b)]

variable {I : Type*} [Fintype I]

def evaluate (u v : I → ℕ) (c : I → ℝ) (x y : ℝ) := ∑ k, c k * mon x y (u k) (v k)

theorem invariant (u v : I → ℕ) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (sym : evaluate u v c 2 8 = evaluate u v c 8 2) :
    evaluate u v c 4 4 ≤ evaluate u v c 2 8 := by
  have h : 2*evaluate u v c 4 4 ≤ evaluate u v c 2 8 + evaluate u v c 8 2 := by
    unfold evaluate
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left (swap_bound ..) (hc i)
  linarith

theorem control :
    (2:ℝ)*8 = 4*4 ∧ (4:ℝ)+4 < 2+8 ∧
    ¬ ((4:ℝ) ≤ 2 ∧ (4:ℝ) ≤ 8) ∧ ¬ ((4:ℝ) ≤ 8 ∧ (4:ℝ) ≤ 2) := by
  norm_num

end
end V88.LiftOrder
