import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The exact two properties of n! used in the filter. -/
namespace V88.Ladder
open Finset

def multiplicity (p n : ℕ) := n.factorial.factorization p

theorem before {p n : ℕ} (hp : p.Prime) (lt : n < p) :
    multiplicity p n = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  induction n with
  | zero => simpa using hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ]
    intro h
    rcases hp.dvd_mul.mp h with e|e
    · exact lt.not_ge (Nat.le_of_dvd (by omega) e)
    exact ih (by omega) e

theorem after {p n h : ℕ} (hp : p.Prime) (le : h*p ≤ n) :
    h ≤ multiplicity p n := by
  have b : Nat.log p n < Nat.log p n+2 := by omega
  rw [multiplicity,Nat.factorization_factorial hp b]
  have t := single_le_sum (f := fun i => n / p^i) (s := Ico 1 (Nat.log p n+2))
    (fun i _ => Nat.zero_le _) (mem_Ico.mpr (show 1 ≤ 1 ∧ 1 < Nat.log p n+2 by omega))
  rw [pow_one] at t
  exact ((Nat.le_div_iff_mul_le hp.pos).mpr le).trans t

theorem active {p k B : ℕ} (hp : p.Prime) (le : p^k ≤ B) :
    k ≤ multiplicity p B := by
  have dv := Nat.dvd_factorial (pow_pos hp.pos k) le
  have ineq := (Nat.factorization_le_iff_dvd (pow_pos hp.pos k).ne'
    (Nat.factorial_ne_zero B)).mpr dv p
  simpa [multiplicity,Nat.factorization_pow,hp.factorization_self] using ineq

theorem increasing (p : ℕ) : Monotone (multiplicity p) := by
  intro i j h
  exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero i)
    (Nat.factorial_ne_zero j)).mpr (Nat.factorial_dvd_factorial h) p

end V88.Ladder
