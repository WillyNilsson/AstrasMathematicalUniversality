module

public import Astra.RowScale

/-!
# Field and column parameters above radius two

The field order is of order u^r. The head group is of order at most
u^(r²), since the columns number O_r(uq) and the head order is bounded
by twice their prescribed lower scale to the rth power divided by q.
-/
@[expose] public section

namespace Astra.Hamming.Sequential
open Finset Green40Leaders Green40Record Real
open scoped Classical
noncomputable section

variable {m d q r e u P a : ℕ} {Y : Type} [AddCommGroup Y] {c : Fin m → Y}
  {S : Finset (Fin m)} {i : Fin m} {y : Y} {F : Finset (Finset (Fin m))}

def tolerance (r u : ℕ) := (8*u*r)^r
def fieldCoeff (r : ℕ) := 3*aCoeff r+20*(1+8*r*r+r)+r+1
def index (r u : ℕ) := Nat.log 2 (fieldCoeff r*u^r)+1
def order (r u : ℕ) := 2^index r u
def blockCoeff (r : ℕ) := loadFactor r (3^r)+4*r^2+2*r+5
def baseCount (r u q : ℕ) := blockCoeff r*u*q

theorem tol_eq (r u : ℕ) : tolerance r u=aCoeff r*u^r := by
  unfold tolerance aCoeff
  rw [←mul_pow]
  ring

theorem tol_pos (rp : 1 ≤ r) (up : 1 ≤ u) : 0 < tolerance r u := by
  unfold tolerance;positivity

theorem order_range (r : ℕ) (up : 1 ≤ u) :
    fieldCoeff r*u^r < order r u ∧ order r u ≤ (2*fieldCoeff r)*u^r := by
  have p : 0 < fieldCoeff r*u^r := by unfold fieldCoeff;positivity
  obtain ⟨le,lt⟩ := dyadic _ p
  unfold order index
  rw [pow_succ',mul_assoc]
  exact ⟨lt,Nat.mul_le_mul_left _ le⟩

theorem order_enough (rp : 3 ≤ r) (up : 1 ≤ u) (big : fieldCoeff r*u^r < q) :
    u ≤ q ∧ r ≤ q ∧ 3*tolerance r u+1 ≤ q ∧
      2*(tolerance r u:ℝ) ≤ exp (q/(20*(u:ℝ)^2)) := by
  have upow : u ≤ u^r := Nat.le_self_pow (by omega) _
  have u2 : u^2 ≤ u^r := Nat.pow_le_pow_right up (by omega)
  have u3 : u^3 ≤ u^r := Nat.pow_le_pow_right up rp
  have one : 1 ≤ u^r := by omega
  have lower : 20*u^2*(1+8*r*r+r*u) ≤ q := by
    have ub : 20*u^2*(1+8*r*r+r*u) ≤ 20*(1+8*r*r+r)*u^r := by
      linarith only [Nat.mul_le_mul_left (20*(1+8*r*r)) u2,Nat.mul_le_mul_left (20*r) u3]
    exact ub.trans ((Nat.mul_le_mul_right _ (by unfold fieldCoeff;omega :
      20*(1+8*r*r+r) ≤ fieldCoeff r)).trans big.le)
  have fr : r ≤ fieldCoeff r := by unfold fieldCoeff;omega
  have fa : 3*aCoeff r ≤ fieldCoeff r := by unfold fieldCoeff;omega
  have fp : 1 ≤ fieldCoeff r := by unfold fieldCoeff;omega
  refine ⟨upow.trans ((Nat.le_mul_of_pos_left _ fp).trans big.le),
    fr.trans ((Nat.le_mul_of_pos_right _ one).trans big.le),?_,?_⟩
  · rw [tol_eq,←mul_assoc]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ fa) big)
  have p : (0:ℝ)<u := by exact_mod_cast up
  have h : (1:ℝ)+8*r*r+r*u ≤ q/(20*(u:ℝ)^2) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast lower
  have le (t : ℝ) : t ≤ exp t := by linarith only [add_one_le_exp t]
  apply le_trans _ (exp_le_exp.mpr h)
  rw [tol_eq,aCoeff]
  push_cast
  rw [exp_add,exp_add,mul_comm (8*(r:ℝ)),exp_natCast_mul,exp_natCast_mul,←mul_assoc]
  exact mul_le_mul (mul_le_mul (by linarith only [add_one_le_exp (1:ℝ)])
    (pow_le_pow_left₀ (by positivity) (le _) _) (by positivity) (exp_pos _).le)
    (pow_le_pow_left₀ (by positivity) (le _) _) (by positivity) (by positivity)

theorem base_limits (up : 1 ≤ u) (uq : u ≤ q) :
    q ≤ baseCount r u q ∧ 2*r ≤ baseCount r u q ∧
    u*(r+3)+2 ≤ baseCount r u q ∧ (2*u*r)^2 ≤ baseCount r u q ∧
    loadFactor r (3^r)*u*q ≤ baseCount r u q := by
  have h : 0 < q := by omega
  have p : 0 < blockCoeff r := by unfold blockCoeff;omega
  have x : blockCoeff r*u ≤ baseCount r u q := Nat.le_mul_of_pos_right _ h
  have y : blockCoeff r ≤ blockCoeff r*u := Nat.le_mul_of_pos_right _ up
  refine ⟨Nat.le_mul_of_pos_left _ (by positivity),?_,?_,?_,?_⟩
  · unfold blockCoeff at *;omega
  · have g := Nat.mul_le_mul_right u (show r+5 ≤ blockCoeff r by unfold blockCoeff;omega)
    linarith only [g,x,up]
  · unfold baseCount
    have b : 4*r^2 ≤ blockCoeff r := by unfold blockCoeff;omega
    linarith only [Nat.mul_le_mul (Nat.mul_le_mul_right u b) uq]
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold blockCoeff;omega))

end
end Astra.Hamming.Sequential
