import V88.ShortMass

/-! Elementary product inequalities for a change of column weights. -/
namespace V88.ExactSupport
open Finset
noncomputable section

variable {X : Type}

theorem one_sum (t : Finset X) (p : X → ℝ) (hp : ∀ i, 0 ≤ p i) :
    1 + ∑ i ∈ t, p i ≤ ∏ i ∈ t, (1+p i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha]
    have hn := mul_nonneg (hp a) (Finset.sum_nonneg (s := s) fun i _ => hp i)
    exact le_trans (by linarith) (mul_le_mul_of_nonneg_left ih (by linarith [hp a] : 0 ≤ 1+p a))

theorem shrink (t : Finset X) (p : X → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) :
    (1+∑ i ∈ t, p i) * (∏ i ∈ t, (1 - p i)) ≤ 1 := by
  have hn := Finset.prod_nonneg (s := t) fun i _ => sub_nonneg.mpr (h1 i)
  apply (mul_le_mul_of_nonneg_right (one_sum t p hp) hn).trans
  rw [← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ _i ∈ t, (1 : ℝ) := by
      exact Finset.prod_le_prod₀ (fun i _ =>
        mul_nonneg (by linarith [hp i]) (sub_nonneg.mpr (h1 i)))
        (fun i _ => by nlinarith [sq_nonneg (p i)])
    _ = _ := by simp

end
end V88.ExactSupport
