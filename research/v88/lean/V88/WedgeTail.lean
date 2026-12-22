import V88.TwoEnds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A bound on the exponential moment of the exterior powers of a
two by two map. The j-th multiplicity is the square of a binomial. -/
namespace V88.Mark
open Finset Real
noncomputable section

def offset (n j : ℕ) := (n : ℝ)/2-j

theorem moment (n : ℕ) (u : ℝ) :
    (∑ j ∈ range (n+1), (n.choose j : ℝ)^2 * exp (4*u*offset n j)) ≤
      4^n * exp (n*u^2) := by
  let f (j : ℕ) := exp (-u)^j * exp u^(n-j) * (n.choose j : ℝ)
  have he (j : ℕ) (hj : j ∈ range (n+1)) :
      (n.choose j : ℝ)^2 * exp (4*u*offset n j) = f j ^ 2 := by
    have le : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    unfold f
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add,Nat.cast_sub le,mul_pow,← exp_nat_mul,
      Nat.cast_ofNat,mul_comm _ ((n.choose j : ℝ)^2)]
    unfold offset
    congr 2
    ring
  have h := Real.cosh_le_exp_half_sq u
  rw [cosh_eq] at h
  have hx : exp (-u)+exp u ≤ 2 * exp (u^2/2) := by linarith
  calc
    _ = ∑ j ∈ range (n+1), f j ^ 2 := sum_congr rfl he
    _ ≤ (∑ j ∈ range (n+1), f j)^2 := sum_sq_le_sq_sum_of_nonneg
      (fun j _ => by unfold f; positivity)
    _ = ((exp (-u) + exp u)^n)^2 := by rw [add_pow]
    _ ≤ ((2 * exp (u^2/2))^n)^2 := by gcongr
    _ = _ := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, mul_pow,← exp_nat_mul,Nat.cast_ofNat,
        show (2:ℝ)*(u^2/2) = u^2 by ring, show (2:ℝ)^2 = 4 by norm_num,
        mul_pow,← exp_nat_mul]

theorem submass (n : ℕ) (w : ℕ → ℝ)
    (pos : ∀ i ∈ range (n+1), 0 ≤ w i)
    (cap : ∀ i ∈ range (n+1), w i ≤ (n.choose i : ℝ)^2)
    {R : ℝ} (mass : ∑ i ∈ range (n+1), w i = R) (hr : 0 < R) (u : ℝ) :
    4*u*((∑ i ∈ range (n+1), w i * offset n i)/R) ≤ log ((4:ℝ)^n/R) + n*u^2 := by
  let s := range (n+1)
  have h := convexOn_exp.map_sum_le (t := s) (w := fun i => w i/R)
    (p := fun i => 4*u*offset n i)
    (fun i hi => div_nonneg (pos i hi) hr.le)
    (by simp_rw [div_eq_mul_inv]; rw [← sum_mul,mass,mul_inv_cancel₀ hr.ne']) (by simp)
  simp only [smul_eq_mul] at h
  have eq (g : ℕ → ℝ) : ∑ i ∈ s, w i / R * g i = (∑ i ∈ s, w i * g i)/R := by
    rw [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq,eq] at h
  have hb : ∑ i ∈ s, w i * (4*u*offset n i) = 4*u*∑ i ∈ s, w i * offset n i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hb,mul_div_assoc] at h
  apply exp_le_exp.mp
  rw [exp_add,exp_log (by positivity),div_mul_eq_mul_div]
  refine h.trans (div_le_div_of_nonneg_right (le_trans ?_ (moment n u)) hr.le)
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (cap _ hi) (exp_pos _).le

end
end V88.Mark
