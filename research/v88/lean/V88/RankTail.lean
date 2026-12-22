import V88.MarkedProduct

/-! Quantitative estimates for primes outside the selected complementary
pair. The order and rank hypotheses are obtained by the matrix argument. -/
namespace V88.Mark
open Finset Real
noncomputable section

theorem rank_log {x L z : ℝ} (pos : 1 ≤ x) (cap : x ≤ L)
    (deficit : 1-1/x ≤ z) : log x ≤ (1+log L)*z := by
  have hx : 0 < x := by linarith
  have hL : 0 ≤ log L := log_nonneg (pos.trans cap)
  have he : 0 ≤ 1-1/x := by
    exact sub_nonneg.mpr ((div_le_iff₀ hx).mpr (by simpa using pos))
  calc
    _ ≤ (1+log x)*(1-1/x) := by
      field_simp
      linarith [log_le_sub_one_of_pos hx]
    _ ≤ (1+log L)*z :=
      mul_le_mul (by linarith [Real.log_le_log hx cap]) deficit he (by linarith)

theorem weighted_rank {ι : Type} (I : Finset ι) (x w z : ι → ℝ) (L U : ℝ)
    (big : 1 ≤ L) (hp : ∀ i ∈ I, 0 ≤ w i) (hx : ∀ i ∈ I, 1 ≤ x i)
    (cap : ∀ i ∈ I, x i ≤ L) (loss : ∀ i ∈ I, 1-1/x i ≤ z i)
    (budget : ∑ i ∈ I, w i*z i ≤ U) :
    ∑ i ∈ I, w i * log (x i) ≤ (1+log L)*U := by
  have hp' := log_nonneg big
  apply le_trans _ (mul_le_mul_of_nonneg_left budget (by linarith : 0 ≤ 1+log L))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm (1+log L)]
  exact mul_le_mul_of_nonneg_left (rank_log (hx i hi) (cap i hi) (loss i hi)) (hp i hi)

theorem budget {R m D b U E A T : ℝ}
    (hr : 0 < R) (split : T = A + R*E)
    (inside : R * ((m-D)*b) ≤ A)
    (outside : T ≤ R * (m*b + D*U)) :
    E ≤ D * (b + U) := by
  apply le_of_mul_le_mul_left _ hr
  linarith

theorem absorb {h r h' r' e q C : ℝ}
    (hq : 0 ≤ q) (large : (1-e)*h ≤ h') (small : r' ≤ r+e*h)
    (comp : h' ≤ C+q*r') (slack : 0 < 1-e*(1+q)) :
    h ≤ (C+q*r)/(1-e*(1+q)) := by
  rw [le_div_iff₀ slack]
  linarith [mul_le_mul_of_nonneg_left small hq]

end
end V88.Mark
