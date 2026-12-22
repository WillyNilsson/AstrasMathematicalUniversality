import V88.TraceAlign

/-! Soft sums over blocks. Normalize the width to one by dividing
all log values by the width. -/
namespace V88.TraceLoss
open Finset Real
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def total (x : ι → ℝ) := log (∑ i, exp (x i))

def prob (x : ι → ℝ) (i : ι) := exp (x i - total x)

theorem mass_pos (x : ι → ℝ) : 0 < ∑ i, exp (x i) :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem unit (x : ι → ℝ) : ∑ i, prob x i = 1 := by
  simp only [prob,exp_sub,total,exp_log (mass_pos x),div_eq_mul_inv,
    ← sum_mul,mul_inv_cancel₀ (mass_pos x).ne']

theorem bound (x y : ι → ℝ) :
    (∑ i, prob x i * (y i-x i)) ≤ total y-total x := by
  have t : ∀ i, prob x i * (y i-x i) ≤
      prob y i + prob x i * (total y-total x-1) := by
    intro i
    have h := tangent (x i-total x) (y i-total y)
    unfold prob
    linarith only [h]
  have u := sum_le_sum (s := univ) (fun i _ => t i)
  rw [sum_add_distrib,← sum_mul,unit,unit] at u
  linarith

def shift (x d : ι → ℝ) (r : ℝ) := fun i => x i - d i/r

theorem bracket (x d : ι → ℝ) {r : ℝ} (pos : 0 < r) :
    (∑ i, prob (shift x d r) i * d i) ≤ r*(total x-total (shift x d r)) ∧
    r*(total x-total (shift x d r)) ≤ ∑ i, prob x i * d i := by
  have v := mul_le_mul_of_nonneg_left (bound (shift x d r) x) pos.le
  have u := mul_le_mul_of_nonneg_left (bound x (shift x d r)) pos.le
  rw [mul_sum] at v u
  constructor
  · apply le_trans _ v
    exact sum_le_sum fun i _ => le_of_eq (by
      rw [shift,sub_sub_cancel,mul_left_comm,mul_div_cancel₀ _ pos.ne'])
  · rw [← neg_le_neg_iff,← mul_neg,neg_sub,← sum_neg_distrib]
    apply le_trans _ u
    exact sum_le_sum fun i _ => le_of_eq (by
      simp only [shift,sub_right_comm (x i),sub_self,zero_sub,mul_neg,
        mul_left_comm r (prob x i),mul_div_cancel₀ _ pos.ne'])

end
end V88.TraceLoss
