import V88.LadderTel
import V88.LadderPrime

/-! The factorial tail, with a bound independent of the endpoint B. -/
namespace V88.Ladder
open Finset Real
noncomputable section

def weight (p h : ℕ) := (1/((p:ℝ)^2))^h

theorem block {p h : ℕ} (hp : p.Prime) (pos : 1 ≤ h) :
    (∑ i ∈ Ico (h*p) ((h+1)*p), inc i * weight p (multiplicity p i))
      ≤ weight p h := by
  have two : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pp : (0:ℝ) < p := by linarith
  have ub : 1/((p:ℝ)^2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have cut (i : ℕ) (hi : i ∈ Ico (h*p) ((h+1)*p)) :
      inc i * weight p (multiplicity p i) ≤ 1/(p:ℝ) * weight p h := by
    have le := (mem_Ico.mp hi).1
    have pi := (Nat.le_mul_of_pos_left p pos).trans le
    have lt : 0 < i := hp.pos.trans_le pi
    have order : (p:ℝ) ≤ i := by exact_mod_cast pi
    have k : inc i ≤ 1/(p:ℝ) :=
      (inc_le (pp.trans_le order)).trans (one_div_le_one_div_of_le pp order)
    exact mul_le_mul k (pow_le_pow_of_le_one (by positivity) ub (after hp le))
      (by unfold weight; positivity) (by positivity)
  have t := sum_le_card_nsmul _ _ _ cut
  rw [nsmul_eq_mul,Nat.card_Ico,add_mul,one_mul,Nat.add_sub_cancel_left] at t
  rw [add_mul,one_mul]
  convert t using 1
  field_simp

theorem telescope {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (∑ i ∈ Ico p ((n+1)*p), inc i * weight p (multiplicity p i))
      ≤ (1-weight p n)/((p:ℝ)^2-1) := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    have h : p ≤ (n+1)*p := Nat.le_mul_of_pos_left p (by omega)
    have k : (n+1)*p ≤ (n+1+1)*p := Nat.mul_le_mul_right _ (by omega)
    rw [← sum_Ico_consecutive _ h k]
    apply le_trans (add_le_add ih (block hp (by omega)))
    have two : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have pp : (0:ℝ) < p := by linarith
    have r : 0 < (p:ℝ)^2-1 := by nlinarith
    unfold weight
    apply le_of_eq
    rw [pow_succ (1/((p:ℝ)^2)) n]
    have eq : ((1/((p:ℝ)^2))^n * (1/((p:ℝ)^2))) * (p:ℝ)^2 = (1/((p:ℝ)^2))^n := by
      rw [mul_assoc,one_div_mul_cancel (by positivity),mul_one]
    rw [eq_div_iff r.ne',add_mul,div_mul_cancel₀ _ r.ne',mul_sub,eq]
    ring

theorem tail {p B : ℕ} (hp : p.Prime) (R : ℝ) (hr : 0 ≤ R) (u : ℕ → ℝ)
    (le : ∀ i ≥ p, u i ≤ R*weight p (multiplicity p i)) :
    ∑ i ∈ Ico p B, inc i*u i ≤ R/((p:ℝ)^2-1) := by
  have hi : B ≤ (B+1)*p := (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ hp.pos)
  have k := sum_le_sum (s := Ico p B)
    (fun i h => mul_le_mul_of_nonneg_left (le i (mem_Ico.mp h).1)
      (inc_pos (hp.pos.trans_le (mem_Ico.mp h).1)).le)
  apply le_trans k
  simp_rw [mul_left_comm (inc _) R]
  rw [← mul_sum,div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ hr
  have sub : Ico p B ⊆ Ico p ((B+1)*p) := by
    intro i mem
    exact mem_Ico.mpr ⟨(mem_Ico.mp mem).1,(mem_Ico.mp mem).2.trans_le hi⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub
    (fun i h _ => mul_nonneg (inc_pos (hp.pos.trans_le (mem_Ico.mp h).1)).le
      (by unfold weight; positivity)))
  apply le_trans (telescope hp B)
  have two : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact div_le_div_of_nonneg_right (sub_le_self _ (by unfold weight; positivity))
    (by nlinarith)

end
end V88.Ladder
