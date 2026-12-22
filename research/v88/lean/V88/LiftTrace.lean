import V88.LiftCharge

/-! Evaluation of the full trace product and of the trace with one
conjugate removed. Both arrays are read over the ground field. -/
namespace V88.LiftOrder
open Finset Real
noncomputable section

variable {I : Type*} [Fintype I]

def total (W : ℝ) (a : I → ℝ) := W * log (∑ i, exp (a i / W))

def complete (W : ℝ) (a : I → ℝ) :=
  total W (fun _ : I => ∑ i, a i)

def lacking (W : ℝ) (a : I → ℝ) :=
  total W (fun i => (∑ j, a j) - a i)

variable [Nonempty I]

theorem difference (W : ℝ) (a : I → ℝ) :
    complete W a - lacking W a = charge W a := by
  let s := (∑ j, a j)/W
  have ps : 0 < ∑ i, exp (-(a i/W)) := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  have full : complete W a = W*(log (Fintype.card I)+s) := by
    unfold complete total
    rw [sum_const,card_univ,nsmul_eq_mul,log_mul card_pos.ne' (exp_pos _).ne',log_exp]
  have drop : lacking W a = W*(s + log (∑ i, exp (-(a i/W)))) := by
    have e (i : I) : exp (((∑ j, a j) - a i) / W) = exp s * exp (-(a i/W)) := by
      rw [sub_div,sub_eq_add_neg,exp_add]
    unfold lacking total
    simp_rw [e]
    rw [← mul_sum,log_mul (exp_pos _).ne' ps.ne',log_exp]
  rw [full,drop]
  unfold charge soft avg
  rw [log_mul (inv_pos.mpr card_pos).ne' ps.ne',log_inv]
  ring

theorem gaps (W : ℝ) (a b : I → ℝ) :
    charge W b ≤ charge W a ↔
      lacking W a - lacking W b ≤ complete W a - complete W b := by
  rw [← difference,← difference]
  constructor <;> intro <;> linarith

end
end V88.LiftOrder
