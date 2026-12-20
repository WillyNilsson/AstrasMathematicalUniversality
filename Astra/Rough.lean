module

public import Astra.Sieve

/-!
# An alphabet just below a prescribed power of two

For z = 2^k, k ≥ 13, an integer q between (z-2)z^399 and
(z-1)z^399 has all its prime factors above z. We keep multiplicities
when we later build a product of projective colorings.
-/
@[expose] public section

namespace Astra.Alphabet
open Finset
open scoped Classical
noncomputable section

variable {a b k z q : ℕ}

theorem guaranteed (hk : 13 ≤ k) (sz : z=2^k) (gap : b=a+z^399) :
    (survivors (primes k) a b).Nonempty := by
  let S := primes k
  have large : 8192 ≤ z := sz ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have pos : 0 < z := by omega
  have bd : 4*cost k 1 ≤ (z:ℝ)^398 := by
    rw [sz,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]
    unfold cost
    rw [show (4:ℝ) = 2^2 by norm_num,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have frac : 1 ≤ (z:ℝ)*density S := density_floor pos (by rw [sz];exact subset_refl _)
  have exp := mul_le_mul_of_nonneg_left frac (show 0 ≤ (z:ℝ)^398 by positivity)
  have claim : (z:ℝ)^398 ≤ (z:ℝ)^399 * density S := by
    simpa only [mul_one,←mul_assoc,←pow_succ] using exp
  have diff : ((b:ℝ)-a)=(z:ℝ)^399 := by rw [gap];push_cast;ring
  have h := (abs_le.mp (sieve k 1 S (subset_refl _) a b (by omega))).1
  unfold err at h
  rw [diff,show tol 1 = 1/2 by simp [tol]] at h
  have n : 0 < ((survivors S a b).card:ℝ) := by
    linarith only [h,bd,claim,cost_pos k 1]
  exact card_pos.mp (Nat.cast_pos.mp n)

structure Rough (z q : ℕ) : Prop where
  positive : 0 < q
  upper : (z+1)*q ≤ z*z^400
  lower : z*z^400 ≤ (z+3)*q
  factors : ∀ p ∈ q.primeFactorsList, z < p
  number : q.primeFactorsList.length ≤ 400

theorem Rough.size (h : Rough z q) (zp : 0 < z) : q ≤ z^400 :=
  Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right q (Nat.le_succ z)).trans h.upper) zp

set_option exponentiation.threshold 500 in
theorem rough_exists (hk : 13 ≤ k) (sz : z=2^k) : ∃ q, Rough z q := by
  have large : 8192 ≤ z := sz ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk
  let a := (z-2)*z^399
  let b := a+z^399
  obtain ⟨q,hq⟩ := guaranteed (a:=a) (b:=b) hk sz rfl
  obtain ⟨mem,avoid⟩ := mem_filter.mp hq
  obtain ⟨lo,up⟩ := mem_Ioc.mp mem
  have pos : 0 < q := by omega
  have fac : ∀ p ∈ q.primeFactorsList, z < p := by
    intro p hp
    by_contra! h
    exact avoid p (Nat.mem_primesLE.mpr ⟨sz ▸ h,Nat.prime_of_mem_primeFactorsList hp⟩)
      (Nat.dvd_of_mem_primeFactorsList hp)
  have eq : a+2*z^399=z^400 := by
    unfold a
    rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
    exact (pow_succ' z 399).symm
  have e : z*z^399 = z^400 := (pow_succ' z 399).symm
  have e' : 6*z^399 ≤ z^400 := by rw [←e];exact Nat.mul_le_mul_right _ (by omega)
  have ub : q ≤ z^400 := by unfold b at up;omega
  refine ⟨q,pos,?_,?_,fac,?_⟩
  · have u : q+z^399 ≤ z^400 := by unfold b at up;omega
    linarith only [Nat.mul_le_mul_left z u,e,ub]
  · have v := Nat.mul_le_mul_left z (show z^400 ≤ q + 2*z^399 by omega)
    linarith only [v,e,e',eq,lo]
  · have h := List.pow_length_le_prod q.primeFactorsList z (fun p hp => (fac p hp).le)
    rw [Nat.prod_primeFactorsList pos.ne'] at h
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < z)).mp (h.trans ub)

end
end Astra.Alphabet
