import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The finite loss of a matrix padded by unit entries. m denotes
local degrees, D the field degree, g the two-site separation, R
the unpadded rank, Q the padded rank and x the local power sums. -/
namespace V88.Padding
open Finset Real
noncomputable section

variable {ι : Type*}

def polynomial (I : Finset ι) (m : ι → ℕ) (R : ℝ) (x : ι → ℝ) (u : ℝ) :=
  ∏ i ∈ I, (1-(R-x i)*u)^(m i)

def loss (I : Finset ι) (m : ι → ℕ) (D g R Q : ℝ) (x : ι → ℝ) :=
  ∑ i ∈ I, ((m i:ℝ)/D)*(g*log Q-g*log (Q-R+x i))

theorem response (I : Finset ι) (m : ι → ℕ) (D g R Q : ℝ) (x : ι → ℝ)
    (degree : 0 < D) (sep : 0 < g) (rank : R ≤ Q) (pos : 0 < Q)
    (data : ∀ i ∈ I, 0 < x i) :
    exp (-(D/g)*loss I m D g R Q x) = polynomial I m R x (1/Q) := by
  rw [loss,mul_sum,exp_sum,polynomial]
  apply prod_congr rfl
  intro i hi
  have num : 0 < Q-R+x i := by linarith [data i hi]
  have h : 1-(R-x i)*(1/Q) = (Q-R+x i)/Q := by field_simp; ring
  rw [h,← exp_log (pow_pos (div_pos num pos) (m i)),log_pow,log_div num.ne' pos.ne']
  congr 1
  field_simp
  ring

theorem affine (I : Finset ι) (m : ι → ℕ) (R : ℝ) (x : ι → ℝ)
    {Q : ℝ} (p : 0 < Q) (rank : R ≤ Q)
    (data : ∀ i ∈ I, 0 < x i ∧ x i ≤ R) :
    0 < polynomial I m R x (1/Q) ∧ polynomial I m R x (1/Q) ≤ 1 := by
  have h (i : ι) (hi : i ∈ I) : 0 < 1-(R-x i)*(1/Q) ∧ 1-(R-x i)*(1/Q) ≤ 1 := by
    have d := data i hi
    constructor
    · rw [← div_eq_mul_one_div]
      exact sub_pos.mpr ((div_lt_one p).mpr (by linarith))
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr d.2) (one_div_pos.mpr p).le)
  exact ⟨prod_pos (fun i hi => pow_pos (h i hi).1 _),
    prod_le_one₀ (fun i hi => pow_nonneg (h i hi).1.le _)
      (fun i hi => pow_le_one₀ (h i hi).1.le (h i hi).2)⟩

end
end V88.Padding
