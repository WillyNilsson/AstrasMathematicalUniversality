import V88.LiftFuse
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Negative exponential averages and order up to a common factor. -/
namespace V88.LiftOrder
open Finset Real
noncomputable section

variable {I : Type*} [Fintype I]

def avg (a : I → ℝ) := (Fintype.card I : ℝ)⁻¹ * ∑ i, exp (-a i)
def soft (a : I → ℝ) := -log (avg a)

variable [Nonempty I]

theorem card_pos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos

theorem avg_pos (a : I → ℝ) : 0 < avg a :=
  mul_pos (inv_pos.mpr card_pos)
    (sum_pos (fun _ _ => exp_pos _) univ_nonempty)

theorem power_le (a : I → ℝ) {s : ℝ} (hs : 1 ≤ s) :
    avg a ^ s ≤ avg (fun i => s * a i) := by
  let d := (Fintype.card I : ℝ)
  let p := fun i => exp (-a i)
  have pd : 0 < d := card_pos
  have one : ∑ _i : I, d⁻¹ = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ pd.ne'
  have jp := (convexOn_rpow hs).map_sum_le (p := p) (w := fun _ => d⁻¹)
    (fun _ _ => (inv_pos.mpr pd).le) one (fun i _ => (exp_pos _).le)
  simp only [smul_eq_mul,← mul_sum] at jp
  have val (i) : p i ^ s = exp (-(s * a i)) := by
    rw [rpow_def_of_pos (show 0 < p i from exp_pos _)]
    simp [p,mul_comm]
  simp_rw [val] at jp
  exact jp

theorem scale {a b : I → ℝ} {s : ℝ} (hs : 1 ≤ s) (h : ∀ i, b i ≤ s * a i) :
    soft b ≤ s * soft a := by
  have le : avg a ^ s ≤ avg b := (power_le a hs).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ =>
      exp_le_exp.mpr (neg_le_neg (h i)))) (inv_pos.mpr card_pos).le)
  have bound := log_le_log (rpow_pos_of_pos (avg_pos a) s) le
  rw [log_rpow (avg_pos a)] at bound
  unfold soft
  linarith

end
end V88.LiftOrder
