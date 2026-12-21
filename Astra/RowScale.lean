/-
The root rounding calculation adapts Guillaume Baud (@Norm90732),
Green40.green_40.f_eq_one_for_all.lean, size_data. Apache-2.0.
See LICENSE-Baud and NOTICE.md.
-/
module

public import Astra.RowBounds
public import Astra.Growth

/-!
# A bounded dyadic head space

Round the head count before rounding the number of columns. Keeping
these two magnitudes within explicit factors is important for the
all-length estimate.
-/
@[expose] public section

namespace Astra.Hamming.Sequential
open Finset Green40Leaders Green40Record Real
open scoped Classical
noncomputable section

variable {m d q r e u P a : ℕ} {Y : Type} [AddCommGroup Y] {c : Fin m → Y}
  {S : Finset (Fin m)} {i : Fin m} {y : Y} {F : Finset (Finset (Fin m))}

variable {D : ℕ}

theorem roundRoot (rp : 1 ≤ r) (up : 1 ≤ u)
    (wide : u*(r+3)+2 ≤ D) (big : D^r < q*P) (upper : q*P ≤ 2*D^r) :
    ∃ m : ℕ, D ≤ m ∧ m ≤ 6*r.factorial*D ∧
      (u+1)*(q*P) ≤ u*m.choose r ∧
      (u*m)^r ≤ (u+2)^r*(r.factorial*(q*P)) ∧ m.choose r ≤ 3^r*(q*P) := by
  let A := r.factorial*(q*P)
  have lower : D^r < A := big.trans_le (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  have poss : ∃ t : ℕ, A ≤ t^r := ⟨A,Nat.le_self_pow (by omega) _⟩
  let t := Nat.find poss
  have lo : A ≤ t^r := Nat.find_spec poss
  have lt : D < t := lt_of_not_ge fun le => lower.not_ge (lo.trans (Nat.pow_le_pow_left le _))
  have hi : (t-1)^r ≤ A :=
    (lt_of_not_ge (Nat.find_min poss (show t-1 < t by omega))).le
  let m := t + t/u + r + 1
  have a : u*(m+1-r) ≥ (u+1)*t := by
    have h := Nat.mod_add_div t u
    have z := Nat.mod_lt t up
    rw [show m+1-r=t+t/u+2 by unfold m;generalize t/u=z;omega,mul_add,mul_add,add_mul]
    omega
  have b : u*m ≤ (u+2)*(t-1) := by
    have h := Nat.div_mul_le_self t u
    rw [mul_comm (t/u)] at h
    have le : u*r+3*u+2 ≤ t := by nlinarith
    have p : t-1+1=t := by omega
    apply Nat.le_of_add_le_add_right (b:=u+2)
    rw [←mul_add_one (u+2) (t-1),p]
    unfold m
    nlinarith
  have price : (u*m)^r ≤ (u+2)^r*A :=
    (Nat.pow_le_pow_left b r).trans (by rw [mul_pow];exact Nat.mul_le_mul_left _ hi)
  have fac := Nat.pow_sub_le_descFactorial m r
  rw [Nat.descFactorial_eq_factorial_mul_choose] at fac
  have upm := Nat.descFactorial_le_pow m r
  rw [Nat.descFactorial_eq_factorial_mul_choose] at upm
  have cube : (u*m)^r ≤ (3*u)^r*A :=
    price.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
  refine ⟨m,by unfold m;generalize t/u=z;omega,?_,?_,price,?_⟩
  · have bd : A ≤ (2*r.factorial*D)^r := by
      rw [mul_pow]
      exact (Nat.mul_le_mul_left r.factorial upper).trans
        ((show r.factorial*(2*D^r)=(2*r.factorial)*D^r by ring).le.trans
          (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)))
    apply Nat.le_of_mul_le_mul_left _ up
    apply (Nat.pow_le_pow_iff_left (by omega : r≠0)).mp
    exact (cube.trans (Nat.mul_le_mul_left _ bd)).trans_eq (by rw [←mul_pow];ring)
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < r.factorial*u^(r-1) by positivity)
    calc
      _ = (u+1)*u^(r-1)*A := by unfold A;ring
      _ ≤ (u+1)^r*A := by
        apply Nat.mul_le_mul_right
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show u ≤ u+1 by omega) (r-1))).trans_eq
          (by rw [←pow_succ',Nat.sub_add_cancel rp])
      _ ≤ (u+1)^r*t^r := Nat.mul_le_mul_left _ lo
      _ ≤ u^r*(m+1-r)^r := by rw [←mul_pow,←mul_pow];exact Nat.pow_le_pow_left a r
      _ ≤ u^r*(r.factorial*m.choose r) := Nat.mul_le_mul_left _ fac
      _ = _ := by rw [show u^r=u^(r-1)*u by rw [←pow_succ,Nat.sub_add_cancel rp]];ring
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < u^r*r.factorial by positivity)
    calc
      _ ≤ (u*m)^r := by rw [mul_assoc,mul_pow];exact Nat.mul_le_mul_left _ upm
      _ ≤ (3*u)^r*A := cube
      _ = _ := by unfold A;rw [mul_pow];ring

theorem dyadicHead (rp : 1 ≤ r) (qp : 1 ≤ q) (large : q ≤ D) :
    ∃ b : ℕ, D^r < q*2^b ∧ q*2^b ≤ 2*D^r := by
  have p := Nat.div_pos (large.trans (Nat.le_self_pow (by omega : r ≠ 0) D)) qp
  obtain ⟨lo,hi⟩ := dyadic _ p
  refine ⟨Nat.log 2 (D^r/q)+1,?_,?_⟩
  · rw [pow_succ',mul_comm]
    exact (Nat.div_lt_iff_lt_mul qp).mp hi
  rw [pow_succ',mul_left_comm,mul_comm q]
  exact Nat.mul_le_mul_left 2 ((Nat.le_div_iff_mul_le qp).mp lo)

end
end Astra.Hamming.Sequential
