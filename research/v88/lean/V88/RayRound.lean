import V88.RayMass
import Mathlib.Algebra.Order.Floor.Ring

/-! Rounding real coefficients to nonnegative integers. Only
a pointwise lower bound on the differences is necessary. -/
namespace V88.Stable
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem ceil_step {a d e : ℝ} (pa : 0 ≤ a) (pd : 0 ≤ d) (low : -d ≤ e) :
    a * e ≤ (⌈a⌉₊:ℝ)*e+d := by
  have v := Nat.le_ceil a
  have u := Nat.ceil_lt_add_one pa
  nlinarith [mul_le_mul_of_nonneg_left low (sub_nonneg.mpr v),
    mul_le_mul_of_nonneg_right u.le pd]

theorem rounded {A : (ι → ℝ) → Prop} {g d : ι → ℝ}
    (cap : ∀ p, A p → ∀ i, -d i ≤ g i-p i) (pd : ∀ i, 0 ≤ d i)
    (test : ∀ m : ι → ℕ, ∃ p, A p ∧ (∑ i, (m i:ℝ)*(g i-p i)) ≤ 0)
    (a : ι → ℝ) (pa : ∀ i, 0 ≤ a i) (ε : ℝ) (pos : 0 < ε) :
    ∃ p, A p ∧ (∑ i, a i*(g i-p i)) < ε := by
  let D := ∑ i, d i
  let k := D/ε+1
  have dp : 0 ≤ D := sum_nonneg fun i _ => pd i
  have kp : 0 < k := by unfold k; positivity
  obtain ⟨p,h,v⟩ := test (fun i => ⌈k*a i⌉₊)
  refine ⟨p,h,lt_of_mul_lt_mul_left ?_ kp.le⟩
  have l := sum_le_sum (s := univ) (fun i _ =>
    ceil_step (mul_nonneg kp.le (pa i)) (pd i) (cap p h i))
  rw [sum_add_distrib] at l
  have u : D < k*ε := by
    unfold k
    rw [add_mul,div_mul_cancel₀ _ pos.ne']
    linarith
  rw [mul_sum]
  simp only [← mul_assoc]
  exact l.trans_lt (lt_of_le_of_lt (add_le_of_nonpos_left v) u)

end
end V88.Stable
