module

public import Astra.FineSieve

/-!
# A rough number in every sufficiently long interval

For all sufficiently large dyadic x, every interval of x^5 consecutive
positive integers contains one with no prime factor at most x^2.
The threshold in this sieve is intended only for the asymptotic result.
-/
@[expose] public section

namespace Astra.Alphabet.Fine
open Finset
open scoped Classical
noncomputable section

variable {a b k i j x H : ℕ} {S : Finset ℕ}

theorem density_bound (s : S ⊆ primes k) :
    1 ≤ (2:ℝ)^(256+k/16)*density S := by
  induction k using Nat.strong_induction_on generalizing S with
  | ind k smaller =>
    by_cases small : k < 256
    · have h := density_floor (show 0 < 2^k by positivity) s
      rw [Nat.cast_pow,Nat.cast_ofNat] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (density_nonneg _))
    let i := k-k/13
    let T := S ∩ primes i
    have d : 5/6*density T ≤ density S :=
      density_rel inter_subset_left (thinBand (by omega) s)
    have old := smaller i (by unfold i;omega) (S:=T) inter_subset_right
    have step : 256+i/16+1 ≤ 256+k/16 := by unfold i;omega
    have x : (2:ℝ)^(256+i/16)*density T ≤ 2^(256+i/16+1)*density S := by
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_left d (show (0:ℝ) ≤ 2^(256+i/16) by positivity),
        mul_nonneg (show (0:ℝ) ≤ 2^(256+i/16) by positivity) (density_nonneg T)]
    exact (old.trans x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) step) (density_nonneg _))

theorem gap (huge : sufficient H) (large : 16*(H+400) ≤ j) (sz : x=2^j)
    (len : b=a+x^5) : (survivors (primes (2*j)) a b).Nonempty := by
  let k := 2*j
  let S := primes k
  let u := 256+k/16
  have frac : 1 ≤ (2:ℝ)^u*density S := density_bound (subset_refl _)
  have ex : 7+(H+(k/8+3)*19)+u ≤ j*5 := by unfold u k;omega
  have bd : 128*budget H k 19*(2:ℝ)^u ≤ (x:ℝ)^5 := by
    rw [sz,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]
    unfold budget
    rw [show (128:ℝ)=2^7 by norm_num,←pow_add,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) ex
  have pp : 0 < budget H k 19 := by unfold budget;positivity
  have m := mul_le_mul_of_nonneg_left frac (show 0 ≤ 128*budget H k 19 by positivity)
  have n := mul_le_mul_of_nonneg_right bd (density_nonneg S)
  have h := lower_estimate huge (S:=S) (k:=k) (subset_refl _) (by omega : a ≤ b)
  rw [show (b:ℝ)-a=(x:ℝ)^5 by rw [len];push_cast;ring] at h
  have enough : 0 < ((survivors S a b).card:ℝ) := by
    linarith only [h,m,n,pp]
  exact card_pos.mp (Nat.cast_pos.mp enough)

theorem rough_gap :
    ∃ J : ℕ, ∀ j ≥ J, ∀ x : ℕ, x=2^j → ∀ a : ℕ, ∃ q, a < q ∧ q ≤ a+x^5 ∧
      ∀ p ∈ q.primeFactorsList, x^2 < p := by
  obtain ⟨H,huge⟩ := exists_reserve
  refine ⟨16*(H+400),?_⟩
  intro j hj x sz a
  obtain ⟨q,hq⟩ := gap (a:=a) (b:=a+x^5) huge hj sz rfl
  obtain ⟨mem,avoid⟩ := mem_filter.mp hq
  obtain ⟨lo,up⟩ := mem_Ioc.mp mem
  refine ⟨q,lo,up,?_⟩
  intro p hp
  by_contra! h
  rw [sz,←pow_mul,mul_comm j] at h
  exact avoid p (Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primeFactorsList hp⟩)
    (Nat.dvd_of_mem_primeFactorsList hp)

end
end Astra.Alphabet.Fine
