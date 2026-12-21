module

public import Astra.FineGap
public import Astra.CarryPrice

/-!
# Choosing the two alphabets

For z = x² the first alphabet has order about x⁷ and no small prime
divisors. Projective lines over its prime factors control one part of
a color. A separate alphabet will be chosen for the two final checks.
-/
@[expose] public section

namespace Astra.Hamming.Split
open Finset Astra.Alphabet
open scoped Classical
noncomputable section

variable {b n m u q s z p h t v w j x X B : ℕ}

def Dense (x : ℕ) : Prop :=
  ∀ a : ℕ, ∃ q, a < q ∧ q ≤ a+x^5 ∧ ∀ p ∈ q.primeFactorsList, x^2 < p

theorem dyadicDense :
    ∃ J : ℕ, ∀ j ≥ J, ∀ x : ℕ, x=2^j → 128 ≤ x ∧ Dense x ∧ Dense (4*x^2) := by
  obtain ⟨i,gap⟩ := Fine.rough_gap
  refine ⟨i+7,?_⟩
  intro j hj x sz
  have eq : 4*x^2=2^(2+j*2) := by rw [sz,pow_add,pow_mul];norm_num
  exact ⟨by rw [sz];exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j),
    gap j (by omega) x sz,gap (2+j*2) (by omega) _ eq⟩

theorem directions (big : 128 ≤ x) (qpos : 0 < q) (size : q ≤ 2*x^7)
    (fac : ∀ p ∈ q.primeFactorsList, x^2 < p) :
    ∃ h, Lines 0 q 2 h ∧ x^2*h ≤ (x^2+8)*q := by
  let z := x^2
  have large : 8192 ≤ z := le_trans (by decide : 8192 ≤ 128^2) (Nat.pow_le_pow_left big 2)
  have zp : 0 < z := by omega
  let t := q.primeFactorsList.length
  have count : t ≤ 4 := by
    have low := List.pow_length_le_prod q.primeFactorsList z (fun p hp => (fac p hp).le)
    rw [Nat.prod_primeFactorsList qpos.ne'] at low
    have up : q ≤ z^4 := by
      rw [show z^4=x*x^7 by unfold z;ring]
      exact size.trans (Nat.mul_le_mul_right _ (by omega))
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < z)).mp (low.trans up)
  obtain ⟨h,line,bd⟩ := listLines (by decide : 0 < 2) (show 0 ≤ z^2 by omega)
    q.primeFactorsList (fun _ hp => ⟨Nat.prime_of_mem_primeFactorsList hp,fac _ hp⟩)
  rw [Nat.prod_primeFactorsList qpos.ne'] at line bd
  refine ⟨h,line,?_⟩
  have mult := (shortProduct large (by omega : t ≤ 400)).trans (Nat.mul_le_mul_right (z^t)
    (show z+2*t ≤ z+8 by omega))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < z^t*q by positivity)
  change z^t*(h*q) ≤ (z+1)^t*q^2 at bd
  change z^t*q*(z*h) ≤ z^t*q*((z+8)*q)
  linarith only [Nat.mul_le_mul_left z bd,Nat.mul_le_mul_right (q^2) mult]

theorem firstAlphabet (big : 128 ≤ x) (dense : Dense x) (lower : x^7 ≤ X) (upper : X < 2*x^7) :
    ∃ q h, Lines 0 q 2 h ∧ h ≤ X ∧ q ≤ X ∧ x^7 ≤ 2*q ∧ x^2*(X+1) ≤ (x^2+36)*q := by
  let a := X-17*x^5
  have x7 : 34*x^5 ≤ x^7 := by
    rw [show x^7=x^2*x^5 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have eq : a+17*x^5=X := Nat.sub_add_cancel (by omega)
  obtain ⟨q,lo,hi,fac⟩ := dense a
  have small : q+16*x^5 ≤ X := by omega
  have half : x^7 ≤ 2*q := by omega
  obtain ⟨h,line,bd⟩ := directions big (by omega : 0 < q) (by omega : q ≤ 2*x^7) fac
  refine ⟨q,h,line,?_,by omega,half,?_⟩
  · have xp : 0 < x := by omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < x^2 by positivity)
    linarith only [bd,upper,show q ≤ X by omega,Nat.mul_le_mul_left (x^2) small]
  · have e : X+1 ≤ q+18*x^5 := by omega
    linarith only [Nat.mul_le_mul_left (x^2) e,half]

theorem finalFactors (big : 128 ≤ x) (dense : Dense (4*x^2))
    (enough : 2*x^2*(4*x^2)^5 ≤ t) :
    ∃ r, (∀ p ∈ r.primeFactorsList, (4*x^2)^2 < p) ∧ 0 < r ∧ r ≤ t ∧ x^2*t ≤ (x^2+1)*r := by
  let y := 4*x^2
  have xp : 0 < x := by omega
  have xp' : 0 < x^2 := by positivity
  have size : y^5 ≤ t :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*x^2)).trans enough
  obtain ⟨r,lo,up,fac⟩ := dense (t-y^5)
  have rp : 0 < r := by omega
  change r ≤ t-y^5+y^5 at up
  change 2*x^2*y^5 ≤ t at enough
  refine ⟨r,fac,rp,by omega,?_⟩
  have e : t ≤ r+y^5 := by omega
  linarith only [Nat.mul_le_mul_left (x^2) e,enough,up,size,Nat.sub_add_cancel size,
    Nat.mul_le_mul_right (y^5) xp',e]

theorem finalAlphabet (big : 128 ≤ x) (dense : Dense (4*x^2))
    (mt : m ≤ (4*x^2)^2) (enough : 2*x^2*(4*x^2)^5 ≤ t) :
    ∃ r h, Lines m r 1 h ∧ 0 < r ∧ r ≤ t ∧ x^2*t ≤ (x^2+1)*r := by
  obtain ⟨r,fac,rp,le,side⟩ := finalFactors big dense enough
  obtain ⟨h,line,_⟩ := listLines (by decide : 0 < 1) (show m ≤ ((4*x^2)^2)^1 by rw [pow_one];exact mt)
    r.primeFactorsList (fun p hp => ⟨Nat.prime_of_mem_primeFactorsList hp,fac p hp⟩)
  rw [Nat.prod_primeFactorsList rp.ne'] at line
  exact ⟨r,h,line,rp,le,side⟩

end
end Astra.Hamming.Split
