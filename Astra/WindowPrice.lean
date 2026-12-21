module

public import Astra.PrimeWindow
public import Astra.OneRate
public import Astra.CarryPrice

/-!
# Power savings conditional on a stated prime window

The last field in the two-sphere construction can be selected using
the same window. We give natural-number inequalities before passing
to a real exponent.
-/
@[expose] public section

namespace Astra.Hamming.Short
open Finset Filter Asymptotics
open scoped Classical
noncomputable section

variable {a b d X L B z q p j m M N n t g k r : ℕ}

def Quality (r n z : ℕ) :=
  ∃ (Y : Type) (_ : Fintype Y), SphereColors n r Y ∧
    volume n r*z ≤ (z+40)*Fintype.card Y

theorem budget (dp : 0 < d) (size : L^d ≤ 2^d*z^a)
    (price : 2048^d*z^(k*d+2*a) ≤ n^d) (cap : m ≤ 7*z^(k-1)) (kp : 0 < k) :
    32*z*L*(m*(2*L)) ≤ n := by
  have v : 32*z*L*(m*(2*L)) ≤ 512*z^k*L^2 := by
    have e : z^k=z^(k-1)*z := (by rw [←pow_succ,Nat.sub_add_cancel kp])
    rw [e]
    linarith only [Nat.mul_le_mul_right (64*z*L^2) cap,Nat.zero_le (z^(k-1)*z*L^2)]
  refine v.trans ((Nat.pow_le_pow_iff_left dp.ne').mp (le_trans ?_ price))
  calc
    _ = (512*z^k)^d*(L^d)^2 := by rw [mul_pow,←pow_mul,←pow_mul L,mul_comm 2 d]
    _ ≤ (512*z^k)^d*(2^d*z^a)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)
    _ = _ := by
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,pow_add,mul_comm a 2,
        mul_comm d 2,pow_mul 2 2 d]
      conv_rhs => lhs;rw [show (2048:ℕ)=512*2^2 by decide,mul_pow]
      ring

theorem one (gap : Wind N a b) (dp : 0 < d) (ab : a=b+d) (big : 128 ≤ z)
    (en : N ≤ z) (large : 2048^d*z^(1*d+2*a) ≤ n^d) :
    Quality 1 n z := by
  obtain ⟨L,room,h,lp⟩ := size dp ab big
  have low := budget dp h large (by simp : 1 ≤ 7*z^(1-1)) (by decide)
  obtain ⟨w,t,⟨Y,_,ct,c⟩,fit,_,_,cost⟩ := width gap dp ab big en room lp (by decide : 0<1)
    (by omega : z*1 ≤ (z+1)*1) low
  refine ⟨Y,inferInstance,c.spheres (by omega),?_⟩
  have vol : volume n 1 = n+1 := by rw [volume,sum_range_succ,sum_range_one,
    Nat.choose_one_right,Nat.choose_zero_right,add_comm]
  rw [vol,ct]
  linarith only [cost,Nat.zero_le t]

theorem two (gap : Wind N a b) (dp : 0 < d) (ab : a=b+d) (big : 128 ≤ z)
    (en : N ≤ z) (sz : z=2^j) (large : 2048^d*z^(3*d+2*a) ≤ n^d) :
    Quality 2 n z := by
  obtain ⟨L,room,h,lp⟩ := size dp ab big
  let m := prepLength j-1
  let M := prepBase j
  obtain ⟨mb,ml⟩ := prepDyadic sz
  have mp : 0 < m := by unfold m;omega
  have hi : m ≤ 4*z^2+3*z := by unfold m;omega
  have sq : z ≤ z^2 := Nat.le_self_pow (by decide) _
  have small : m ≤ 7*z^2 := by linarith only [hi,sq]
  have seed : z*m ≤ (z+1)*M := by
    unfold M
    rw [mb]
    linarith only [Nat.mul_le_mul_left z hi,Nat.zero_le (z^2)]
  have low := budget dp h large small (by decide)
  obtain ⟨w,t,src,fit,mt,lt,cost⟩ := width gap dp ab big en room lp mp seed low
  obtain ⟨l,prime,le,lt',side⟩ := near gap dp ab (en.trans (lp.trans lt))
    (room.trans (Nat.pow_le_pow_left lt _)) (by omega)
  have enough : m ≤ l := by omega
  have slope : Slopes m l := by
    simpa using powerSlopes prime (by decide : 0 < 1) (by rwa [pow_one] : m ≤ l^1)
  obtain ⟨Y,_,col,eq⟩ := src.buy (seedSize (recursiveColors j).2) slope le fit
  refine ⟨Y,inferInstance,col,?_⟩
  have zp : 0 < z := by omega
  have loss : (z+10)*(z+2) ≤ z*(z+16) := by nlinarith
  have bd : z*(n+1) ≤ (z+16)*(M*l) := by
    apply Nat.le_of_mul_le_mul_left _ zp
    linarith only [Nat.mul_le_mul_left z cost,Nat.mul_le_mul_left ((z+10)*M) side,
      Nat.mul_le_mul_right (M*l) loss]
  have np : 0 < n := by
    have np' : 0 < n^d := (show 0 < 2048^d*z^(3*d+2*a) by positivity).trans_le large
    exact Nat.pos_of_ne_zero (fun e => by rw [e,zero_pow dp.ne'] at np';omega)
  have vol : 2*volume n 2 ≤ (n+1)^2 := by linarith only [ballDouble n,np]
  have gain : (z+16)^2 ≤ (z+40)*z := by nlinarith
  change 2*Fintype.card Y = (M*l)^2 at eq
  apply Nat.le_of_mul_le_mul_left _ zp
  linarith only [Nat.mul_le_mul_left (z^2) vol,Nat.pow_le_pow_left bd 2,
    Nat.mul_le_mul_right ((M*l)^2) gain,congrArg (fun x => (z+40)*z*x) eq]

end
end Astra.Hamming.Short
