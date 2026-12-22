import V88.FirstHigh
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exact exponential bounds on complementary sets of words. -/
namespace V88.ReverseCut
open Finset Real
noncomputable section

variable {I : Type} [Fintype I]

def mass (f : Fin 3 → ℝ) (w : I → Fin 3) : ℝ := ∏ i, f (w i)
def bump (x y : ℝ) (c : Fin 3) : ℝ :=
  (if c = 0 then x else 0) + (if c = 2 then y else 0)
def pressure (f : Fin 3 → ℝ) (x y : ℝ) := exp x * f 0 + f 1 + exp y * f 2

def earned (w : I → Fin 3) (x y : ℝ) := (count w 0:ℝ)*x + (count w 2:ℝ)*y

theorem earned_eq (w : I → Fin 3) (x y : ℝ) :
    earned w x y = ∑ i, bump x y (w i) := by
  simp only [earned, count, bump, sum_add_distrib, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_zero, Nat.cast_one, sum_mul, ite_mul, one_mul, zero_mul]

theorem total [DecidableEq I] (f : Fin 3 → ℝ) (x y : ℝ) :
    (∑ w : I → Fin 3, exp (earned w x y) * mass f w) =
        pressure f x y ^ Fintype.card I := by
  simp_rw [earned_eq, exp_sum, mass, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : I) (c : Fin 3) => exp (bump x y c)*f c)]
  simp [pressure, Fin.sum_univ_three, bump]

theorem mass_nn (f : Fin 3 → ℝ) (h : ∀ i, 0 ≤ f i) (w : I → Fin 3) :
    0 ≤ mass f w := Finset.prod_nonneg (fun _ _ => h _)

theorem pressure_nn (f : Fin 3 → ℝ) (h : ∀ i, 0 ≤ f i) (x y : ℝ) :
    0 ≤ pressure f x y := by
  unfold pressure
  exact add_nonneg (add_nonneg (mul_nonneg (exp_pos _).le (h _)) (h _))
    (mul_nonneg (exp_pos _).le (h _))

theorem tilted [DecidableEq I] (f : Fin 3 → ℝ) (h : ∀ i, 0 ≤ f i)
    (x y t : ℝ) (W : Finset (I → Fin 3))
    (bound : ∀ w ∈ W, (Fintype.card I : ℝ)*t ≤ earned w x y) :
    (∑ w ∈ W, mass f w) ≤ (exp (-t)*pressure f x y)^Fintype.card I := by
  rw [mul_pow, ← total, Finset.mul_sum]
  refine (sum_le_sum (g := fun w => exp (-t) ^ Fintype.card I *
      (exp (earned w x y)*mass f w)) (fun w hw => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ W) fun w _ _ =>
      mul_nonneg (by positivity) (mul_nonneg (exp_pos _).le (mass_nn f h w)))
  rw [← mul_assoc, ← exp_nat_mul, ← exp_add]
  exact le_mul_of_one_le_left (mass_nn f h w) (one_le_exp_iff.mpr (by linarith [bound w hw]))

end
end V88.ReverseCut
