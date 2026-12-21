import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Lucas

/-! Initial coefficients of the single-pair polynomial. -/
namespace V88.Carry
open Finset
noncomputable section

def moment (p : ℕ) [Fact p.Prime] (a b k : ℕ) : ZMod p :=
  ∑ x : ZMod p, ∑ y : ZMod p, x^a*y^b*((x.val*y.val).choose k : ZMod p)

variable {p : ℕ} [hp : Fact p.Prime]

private theorem choose (n k : ℕ) :
    n.choose (k+1)*(k+1)+n.choose k*k = n.choose k*n := by
  rw [Nat.choose_succ_right_eq, ← mul_add]
  by_cases h : k ≤ n
  · rw [Nat.sub_add_cancel h]
  rw [Nat.choose_eq_zero_of_lt (by omega : n < k), zero_mul, zero_mul]

theorem next (a b k : ℕ) :
    moment p a b (k+1)*((k+1:ℕ) : ZMod p)+ moment p a b k*(k : ZMod p) =
      moment p (a+1) (b+1) k := by
  unfold moment
  simp only [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have t := congrArg (fun z : ℕ => (z : ZMod p)) (choose (x.val*y.val) k)
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at t
  rw [mul_assoc (x^a*y^b),mul_assoc (x^a*y^b),← mul_add,Nat.cast_add,t,pow_succ,pow_succ]
  ring

theorem start (a b : ℕ) :
    moment p a b 0 = (∑ x : ZMod p, x^a) * ∑ y : ZMod p, y^b := by
  simp only [moment,Nat.choose_zero_right,Nat.cast_one,mul_one]
  rw [sum_mul]
  simp_rw [mul_sum]

theorem vanishes (a b k : ℕ) (h : min a b + k < p-1) : moment p a b k = 0 := by
  induction k generalizing a b with
  | zero =>
    rw [start]
    rcases (min_lt_iff.mp (by omega : min a b < p-1)) with t|t
    · rw [FiniteField.sum_pow_lt_card_sub_one _ a (by rwa [ZMod.card]),zero_mul]
    rw [FiniteField.sum_pow_lt_card_sub_one _ b (by rwa [ZMod.card]),mul_zero]
  | succ k ih =>
    have e := next (p:=p) a b k
    rw [ih _ _ (by omega),ih (a+1) (b+1) (by omega),zero_mul,add_zero] at e
    have d : ((k+1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    exact (mul_eq_zero.mp e).resolve_right d

private theorem top : (∑ x : ZMod p, x^(p-1)) = -1 := by
  have e (x : ZMod p) : x^(p-1) = 1 - if x = 0 then 1 else 0 := by
    by_cases h : x = 0
    · have hp' := hp.out.two_le
      simp [h,zero_pow (by omega : p-1 ≠ 0)]
    simp [h, ZMod.pow_card_sub_one_eq_one h]
  simp [e, sum_sub_distrib]

theorem leading (a k : ℕ) (h : a+k = p-1) : moment p a a k ≠ 0 := by
  induction k generalizing a with
  | zero =>
    rw [add_zero] at h
    rw [h,start,top]
    simp
  | succ k ih =>
    intro h0
    have e := next (p:=p) a a k
    rw [h0,vanishes a a k (by omega),zero_mul,zero_mul,add_zero] at e
    exact ih (a+1) (by omega) e.symm

end
end V88.Carry
