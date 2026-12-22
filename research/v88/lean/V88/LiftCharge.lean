import V88.LiftMean

/-! The exact logarithmic cost of retaining one factor in a trace
of the product of all conjugates. -/
namespace V88.LiftOrder
open Finset Real
noncomputable section

variable {I : Type*} [Fintype I]

def charge (W : ℝ) (a : I → ℝ) := W * soft (fun i => a i/W)

theorem permute (W : ℝ) (a : I → ℝ) (e : I ≃ I) :
    charge W (fun i => a (e i)) = charge W a := by
  unfold charge soft avg
  rw [Equiv.sum_comp e (fun i => exp (-(a i/W)))]

variable [Nonempty I] {W : ℝ}

theorem scale_charge (w : 0 < W) {a b : I → ℝ} {s : ℝ} (hs : 1 ≤ s)
    (h : ∀ i, b i ≤ s * a i) : charge W b ≤ s * charge W a := by
  unfold charge
  rw [mul_left_comm s]
  apply mul_le_mul_of_nonneg_left (scale hs ?_) w.le
  intro i
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h i) w.le

theorem floor (w : 0 < W) {a : I → ℝ} {t : ℝ} (h : ∀ i, t ≤ a i) :
    t ≤ charge W a := by
  let d := (Fintype.card I : ℝ)
  have pd : 0 < d := card_pos
  have ub : avg (fun i => a i/W) ≤ exp (-(t/W)) := by
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ =>
      exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (h i) w.le))))
      (inv_pos.mpr pd).le).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ pd.ne',one_mul]
  have lt := log_le_log (avg_pos _) ub
  rw [log_exp] at lt
  unfold charge soft
  rw [mul_comm, ← div_le_iff₀ w]
  linarith

theorem ceiling (w : 0 < W) (a : I → ℝ) (j : I) :
    charge W a ≤ a j + W * log (Fintype.card I) := by
  have le : (Fintype.card I : ℝ)⁻¹ * exp (-(a j/W)) ≤ avg (fun i => a i/W) :=
    mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun i => exp (-(a i/W))) (fun _ _ => (exp_pos _).le) (mem_univ j))
      (inv_pos.mpr card_pos).le
  have t := log_le_log (mul_pos (inv_pos.mpr card_pos) (exp_pos _)) le
  rw [log_mul (inv_pos.mpr card_pos).ne' (exp_pos _).ne',log_inv,log_exp] at t
  have bound := mul_le_mul_of_nonneg_left t w.le
  unfold charge soft
  rw [mul_add,mul_neg,mul_neg,mul_div_cancel₀ _ w.ne'] at bound
  linarith

end
end V88.LiftOrder
