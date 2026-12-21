module

public import Astra.RowParameters

/-!
# Length budget for the untagged columns

Here t is any positive integer with u ≤ 2^t. In particular it can be
chosen of logarithmic size in the reciprocal tolerance u.
-/
@[expose] public section

namespace Astra.Hamming.Sequential
open Finset Green40Leaders Green40Record Real
open scoped Classical
noncomputable section

variable {m d q r e u P a : ℕ} {Y : Type} [AddCommGroup Y] {c : Fin m → Y}
  {S : Finset (Fin m)} {i : Fin m} {y : Y} {F : Finset (Finset (Fin m))}

variable {t : ℕ}

def dFactor (r : ℕ) := blockCoeff r*(2*fieldCoeff r)
def shellCoeff (r : ℕ) :=
  6*r.factorial*dFactor r+(2*fieldCoeff r+r)*(4*dFactor r^r)

theorem index_bound (tp : 1 ≤ t) (log : u ≤ 2^t) (up : 1 ≤ u) :
    index r u ≤ (2*fieldCoeff r+r)*t := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply (order_range r up).2.trans
  rw [add_mul,pow_add]
  apply Nat.mul_le_mul
  · exact Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ tp))
  rw [mul_comm r t,pow_mul]
  exact Nat.pow_le_pow_left log _

theorem sizes (rp : 3 ≤ r) (up : 1 ≤ u) (tp : 1 ≤ t) (log : u ≤ 2^t)
    (le : m ≤ 6*r.factorial*baseCount r u (order r u))
    (top : order r u*P ≤ 2*(baseCount r u (order r u))^r) :
    m*(order r u)^(2*P) ≤ 2^(shellCoeff r*t*u^(r^2)) := by
  have b : baseCount r u (order r u) ≤ dFactor r*u^(r+1) := by
    apply (Nat.mul_le_mul_left (blockCoeff r*u) (order_range r up).2).trans_eq
    rw [dFactor,pow_succ]
    ring
  have l : u^r ≤ order r u := (Nat.le_mul_of_pos_left _
    (show 0 < fieldCoeff r by unfold fieldCoeff;omega)).trans (order_range r up).1.le
  have hd : P ≤ 2*dFactor r^r*u^(r^2) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < u^r by positivity)
    apply ((Nat.mul_le_mul_right P l).trans top).trans
    apply (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left b r)).trans_eq
    rw [mul_pow,←pow_mul,show (r+1)*r=r+r^2 by ring,pow_add]
    ring
  have mm : m ≤ 6*r.factorial*dFactor r*t*u^(r^2) := by
    have hu : u^(r+1) ≤ u^(r^2) := Nat.pow_le_pow_right up (by nlinarith)
    exact (le.trans (Nat.mul_le_mul_left _ b)).trans (by
      rw [←mul_assoc]
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ tp) hu)
  apply (Nat.mul_le_mul_right ((order r u)^(2*P)) (Nat.lt_two_pow_self (n:=m)).le).trans
  rw [order,←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold shellCoeff
  linarith only [mm,Nat.mul_le_mul (index_bound (r:=r) tp log up) hd]

end
end Astra.Hamming.Sequential
