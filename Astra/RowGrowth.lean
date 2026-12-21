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
def upperFactor (r : ℕ) := 6*r.factorial*dFactor r
def logFactor (r : ℕ) := Nat.log 2 (6*r.factorial*blockCoeff r)+1
def fieldDegree (r : ℕ) := (logFactor r+2)*r
def touch (r m : ℕ) := r*m^(r-1)
def shellCoeff (r : ℕ) :=
  upperFactor r+(2*fieldCoeff r+r)*(2*fieldDegree r*(r*upperFactor r^(r-1)))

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


theorem enoughPoints (rp : 3 ≤ r) (up : 1 ≤ u)
    (le : m ≤ 6*r.factorial*baseCount r u (order r u)) :
    m^r ≤ (order r u)^(fieldDegree r) := by
  let q := order r u
  have two : 2 ≤ q := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ index r u by unfold index;omega))
  have uq : u ≤ q := (order_enough rp up (order_range r up).1).1
  have f : 6*r.factorial*blockCoeff r ≤ q^logFactor r :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans (Nat.pow_le_pow_left two _)
  rw [fieldDegree,pow_mul]
  apply Nat.pow_le_pow_left (le.trans _)
  have pay := Nat.mul_le_mul f (Nat.mul_le_mul_right q uq)
  unfold baseCount
  rw [pow_add,pow_two]
  exact (by convert pay using 1;unfold q;ring)

theorem sizes (rp : 3 ≤ r) (up : 1 ≤ u) (tp : 1 ≤ t) (log : u ≤ 2^t)
    (le : m ≤ 6*r.factorial*baseCount r u (order r u)) :
    m*(order r u)^(2*fieldDegree r*touch r m) ≤ 2^(shellCoeff r*t*u^(r^2-1)) := by
  have b : baseCount r u (order r u) ≤ dFactor r*u^(r+1) := by
    apply (Nat.mul_le_mul_left (blockCoeff r*u) (order_range r up).2).trans_eq
    rw [dFactor,pow_succ]
    ring
  have l : m ≤ upperFactor r*u^(r+1) := le.trans
    ((Nat.mul_le_mul_left _ b).trans_eq (by rw [upperFactor,mul_assoc (6*r.factorial)]))
  have hd : touch r m ≤ r*upperFactor r^(r-1)*u^(r^2-1) := by
    apply (Nat.mul_le_mul_left r (Nat.pow_le_pow_left l (r-1))).trans_eq
    have e : (r+1)*(r-1) = r^2-1 := by
      rw [Nat.mul_sub,mul_one]
      have : 1 ≤ r^2 := Nat.one_le_pow _ _ (by omega)
      nlinarith [Nat.sub_add_cancel this,Nat.sub_add_cancel
        (show r+1 ≤ (r+1)*r from Nat.le_mul_of_pos_right _ (by omega))]
    rw [mul_pow,←pow_mul,e,mul_assoc r]
  have mm : m ≤ upperFactor r*t*u^(r^2-1) := by
    have hu : u^(r+1) ≤ u^(r^2-1) := Nat.pow_le_pow_right up (by
      have : r+2 ≤ r^2 := by nlinarith
      omega)
    exact l.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ tp) hu)
  apply (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=m)).le).trans
  rw [order,←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold shellCoeff
  linarith only [mm,Nat.mul_le_mul (index_bound (r:=r) tp log up)
    (Nat.mul_le_mul_left (2*fieldDegree r) hd)]

end
end Astra.Hamming.Sequential
