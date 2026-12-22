import V88.MassView

/-! Drop the excess weight of the largest reading. Only the sum
of weights away from the largest two contributes to the guarantee. -/
namespace V88.View
open Finset
noncomputable section

variable {I : Type*}

theorem worst_two (T : Finset I) (price seen bad : I → ℝ)
    {U W M L H X Y : ℝ} (pos : 0 ≤ W) (ord : W ≤ U)
    (weights : ∀ i ∈ T, 0 ≤ price i ∧ price i ≤ W)
    (nonneg : ∀ i ∈ T, 0 ≤ bad i)
    (x : M-2*L ≤ X) (y : M-2*H ≤ Y)
    (eff : ∀ i ∈ T, M-2*bad i ≤ seen i)
    (cost : L+H+(∑ i ∈ T, bad i) ≤ M)
    (nx : 0 ≤ X) :
    (∑ i ∈ T, price i)*M ≤ U*X + W*Y + ∑ i ∈ T, price i*seen i := by
  have b : (∑ i ∈ T, (price i * M - 2 * W * bad i)) ≤
      ∑ i ∈ T, price i*seen i := by
    apply sum_le_sum
    intro i hi
    have ⟨hp,hu⟩ := weights i hi
    linarith [mul_le_mul_of_nonneg_right hu (nonneg i hi),
      mul_le_mul_of_nonneg_left (eff i hi) hp]
  rw [sum_sub_distrib,← sum_mul,← mul_sum] at b
  linarith [mul_le_mul_of_nonneg_left cost pos, mul_le_mul_of_nonneg_left x pos,
    mul_le_mul_of_nonneg_left y pos,mul_le_mul_of_nonneg_right ord nx]

theorem agreement [DecidableEq I] (T corrupt other : Finset I) (t : ℕ)
    (left : corrupt.card ≤ t) (right : other.card ≤ t) :
    T.card ≤ (T \ (corrupt ∪ other)).card + 2*t := by
  have h := card_le_card_sdiff_add_card (s := T) (t := corrupt ∪ other)
  have he := card_union_le corrupt other
  omega

end
end V88.View
