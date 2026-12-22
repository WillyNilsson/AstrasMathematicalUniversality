import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Accounting by opposite directions. Each check has a constant incoming
log alphabet size. Its contribution cancels when the direction reverses. -/

namespace V88.Ports

open Finset

variable {J : Type*} [Fintype J]

def flux (x a : J → ℝ) : ℝ := ∑ j, a j*x j

def used (o : ℝ) (x d a : J → ℝ) : ℝ := ∑ j, (d j-a j)*(o+x j)

theorem used_eq (o : ℝ) (x d a : J → ℝ) :
    used o x d a =
      ((∑ j, d j) - ∑ j, a j)*o + flux x d - flux x a := by
  simp only [used, flux, mul_add, sub_mul, sum_add_distrib, sum_sub_distrib,
    sum_mul]
  ring

theorem flip (x a : J → ℝ) : flux (-x) a = -flux x a := by
  simp [flux, mul_neg, sum_neg_distrib]

/-- At each tile subtract both occupied contributions from that of the checks. -/
theorem cancel (o : ℝ) (x d a a' : J → ℝ) (mass : ∑ j, a j = ∑ j, a' j) :
    -(used o x d a + used (-o) (-x) d a') = flux x a + flux (-x) a' := by
  rw [used_eq, used_eq, mass, flip x d]
  ring

variable {I C : Type*} [Fintype I] [Fintype C]

def external (p : C → ℝ) (q : I → ℝ) (x d a : J → ℝ) :=
  (∑ c, ((∑ j, d j) - ∑ j, a j)*p c) - ∑ i, used (q i) x d a

theorem balance (p : C → ℝ) (q : I → ℝ) (x d a a' : J → ℝ)
    (mass : ∑ j, a j = ∑ j, a' j) :
    external p q x d a + external (-p) (-q) (-x) d a' =
    Fintype.card I * (flux x a + flux (-x) a') := by
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun i _ => cancel (q i) x d a a' mass)
  rw [sum_neg_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at he
  simp only [external, Pi.neg_apply, mul_neg, sum_neg_distrib, mass]
  linarith

end V88.Ports
