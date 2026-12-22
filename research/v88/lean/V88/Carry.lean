import V88.Covers

/-! Clear the denominator of the low approximation once.
The required estimate on its integer multiple is just a bound on the
absolute sum. The second row is then small for the larger modulus. -/

open Finset Filter Real
open scoped Classical

noncomputable section

namespace V88.Retain

variable {I : Type} [Fintype I]

def mass (X : I → ℤ) := ∑ i, |(X i:ℝ)|

def height (X : I → ℤ) := log (mass X)

theorem mass_pos {X : I → ℤ} (h : X ≠ 0) : 0 < mass X := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  change X i ≠ 0 at hi
  exact lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr hi))
    (single_le_sum (f := fun j => |(X j:ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i))

theorem carry_mass (h c : ℕ) (S Z A : I → ℤ) :
    mass (high h c Z A) ≤ (2:ℝ)^h * mass S + mass (low h c S Z A) := by
  unfold mass
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hi : ((high h c Z A i):ℝ) = (2:ℝ)^h * (S i:ℝ) - (low h c S Z A i:ℝ) := by
    simp only [low, high, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_add]
    push_cast
    ring
  rw [hi]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) h)]

theorem mass_small {X : I → ℤ} {n j b : ℕ}
    (hb : 0 < b) (hjn : n ≤ j) (hjb : j ≤ b*n)
    (bound : mass X ≤ (2:ℝ)^(j-n)) : small height X j (1/(b:ℝ)) := by
  intro hn
  unfold height
  refine (log_le_log (mass_pos hn) bound).trans ?_
  rw [log_pow, Nat.cast_sub hjn, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (log_pos (by norm_num : (1:ℝ) < 2)).le
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h : (j:ℝ)/(b:ℝ) ≤ n := (div_le_iff₀ hb').mpr (by
    rw [mul_comm]
    exact_mod_cast hjb)
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
  exact sub_le_sub_left h _

theorem carry (P : Costs I) (H : Hypotheses P height) (S Z A : I → ℤ)
    (n b k h c : ℕ) (hn : 0 < n) (hb : 0 < b) (hlo : n ≤ h)
    (hhi : h+c ≤ b*n) (deep : (k+2)*n ≤ c)
    (coeff : mass S ≤ (2:ℝ)^(k*n)) (err : mass (low h c S Z A) ≤ (2:ℝ)^(h-n)) :
    ((2:ℝ)^(1/(b:ℝ))-1)*P.r S ≤ 4*P.r A := by
  refine two P H S Z A _ (by positivity) h c (by omega)
    (mass_small hb hlo (by omega) err) (mass_small hb (by omega) hhi ?_)
  refine (carry_mass h c S Z A).trans ?_
  have h1 := mul_le_mul_of_nonneg_left coeff (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) h)
  rw [← pow_add] at h1
  have h2 : mass (low h c S Z A) ≤ (2:ℝ)^(h+k*n) :=
    err.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  refine (add_le_add h1 h2).trans ?_
  rw [← mul_two, ← pow_succ]
  apply pow_le_pow_right₀ (by norm_num)
  rw [add_mul] at deep
  omega

end V88.Retain
