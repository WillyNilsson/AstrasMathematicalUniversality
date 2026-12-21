import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
One sign vector for a finite collection of real linear forms.
A deterministic averaging proof over the finite Boolean cube.
-/

open scoped Classical
open Real Finset
open Fintype (card)

noncomputable section

namespace V88.Signs

variable {I J : Type} [Fintype I] [Fintype J]

def sign (x : Bool) : ℝ := if x then 1 else -1

def sum (s : I → Bool) (x : I → ℝ) : ℝ := ∑ i, sign (s i) * x i

def len (x : I → ℝ) : ℝ := √(∑ i, x i ^ 2)

theorem len_nonneg (x : I → ℝ) : 0 ≤ len x := sqrt_nonneg _

theorem len_sq (x : I → ℝ) : len x ^ 2 = ∑ i, x i ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem moment (x : I → ℝ) (t : ℝ) :
    ∑ s : I → Bool, exp (t * sum s x) ≤
      card (I → Bool) * exp ((t * len x) ^ 2 / 2) := by
  classical
  have eq (s : I → Bool) :
      exp (t * sum s x) = ∏ i, exp (t * (sign (s i) * x i)) := by
    rw [sum, mul_sum, exp_sum]
  simp_rw [eq]
  rw [← Fintype.prod_sum (fun (i : I) (b : Bool) => exp (t * (sign b * x i)))]
  have step (i : I) :
      ∑ b : Bool, exp (t * (sign b * x i)) ≤ 2 * exp ((t * x i) ^ 2 / 2) := by
    rw [Fintype.sum_bool]
    simp only [sign, ite_true, Bool.false_eq_true, ite_false, neg_mul, one_mul, mul_neg]
    linarith [cosh_le_exp_half_sq (t * x i), cosh_eq (t * x i)]
  refine (Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun b _ => (exp_pos _).le)
    fun i _ => step i).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, ← exp_sum, Fintype.card_fun,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, mul_pow, len_sq,
    mul_sum]
  simp_rw [mul_pow, div_eq_mul_inv, ← Finset.sum_mul]

private theorem mgf (x : I → ℝ) (a t : ℝ) (ht : t * len x ≤ a) (pos : 0 ≤ t) :
    ∑ s : I → Bool, exp (t * |sum s x|) ≤
      card (I → Bool) * (2 * exp (a ^ 2 / 2)) := by
  have h : (t * len x) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (mul_nonneg pos (len_nonneg _)) ht 2
  calc
    _ ≤ ∑ s : I → Bool, (exp (t * sum s x) + exp (-t * sum s x)) := by
      refine sum_le_sum fun s _ => ?_
      rcases le_total 0 (sum s x) with h | h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (exp_pos _).le
      · rw [abs_of_nonpos h, mul_neg, neg_mul]
        exact le_add_of_nonneg_left (exp_pos _).le
    _ ≤ card (I → Bool) * exp ((t * len x) ^ 2 / 2) +
        card (I → Bool) * exp ((-t * len x) ^ 2 / 2) := by
      rw [sum_add_distrib]
      exact add_le_add (moment x t) (moment x (-t))
    _ ≤ _ := by
      rw [neg_mul, neg_sq, ← mul_add, ← two_mul]
      gcongr

/-- All the tests use just one signing. No independence assumptions on the tests. -/
theorem simultaneous (x : J → I → ℝ) {a : ℝ} (pos : 0 < a)
    (many : 2 * card J ≤ exp (a ^ 2 / 2)) :
    ∃ s : I → Bool, ∀ j, |sum s (x j)| ≤ a * len (x j) := by
  let t (j) := a / len (x j)
  let f (s : I → Bool) (j) := exp (t j * |sum s (x j)|)
  have bd (j : J) : t j * len (x j) ≤ a := by
    rcases (len_nonneg (x j)).eq_or_lt with h | h
    · simp [t, ← h, pos.le]
    · exact (div_mul_cancel₀ _ h.ne').le
  have total : ∑ s : I → Bool, ∑ j, f s j ≤ ∑ _s : I → Bool, exp (a ^ 2) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _j : J, (card (I → Bool) : ℝ) * (2 * exp (a ^ 2 / 2)) :=
        sum_le_sum fun j _ => mgf (x j) a (t j) (bd j) (div_nonneg pos.le (len_nonneg _))
      _ = (card (I → Bool) : ℝ) * (2 * card J * exp (a ^ 2 / 2)) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring
      _ ≤ (card (I → Bool) : ℝ) * (exp (a ^ 2 / 2) * exp (a ^ 2 / 2)) := by
        gcongr
      _ = _ := by
        rw [← exp_add, add_halves, sum_const, card_univ, nsmul_eq_mul]
  obtain ⟨s, _, hs⟩ := exists_le_of_sum_le univ_nonempty total
  refine ⟨s, fun j => ?_⟩
  have h : f s j ≤ exp (a ^ 2) :=
    (single_le_sum (f := f s) (fun _ _ => (exp_pos _).le) (mem_univ j)).trans hs
  rcases (len_nonneg (x j)).eq_or_lt with zero | hp
  · have vanish : ∀ i, x j i = 0 := by
      intro i
      have hi := single_le_sum (f := fun i => x j i ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
      rw [← len_sq, ← zero] at hi
      nlinarith
    simp [sum, vanish, ← zero]
  have z : a / len (x j) * |sum s (x j)| ≤ a ^ 2 := exp_le_exp.mp h
  rw [div_mul_eq_mul_div, div_le_iff₀ hp, sq, mul_assoc] at z
  exact le_of_mul_le_mul_left z pos

end V88.Signs
