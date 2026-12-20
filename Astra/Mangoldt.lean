module

public import Astra.Avoid
public import Mathlib.NumberTheory.Chebyshev

/-!
# An elementary estimate of the von Mangoldt sum

Summing the divisor identity for log and using Chebyshev's bound gives
an additive error independent of the endpoint. Subtracting at two
endpoints avoids any estimate on individual prime gaps.
-/
@[expose] public section

namespace Astra.Alphabet
open Finset Real
open ArithmeticFunction hiding log id
open scoped Classical
noncomputable section

variable {N p j k : ℕ}

def totalLog (N : ℕ) : ℝ := ∑ i ∈ range N, log ((i:ℝ)+1)
def mangoldt (N : ℕ) : ℝ := ∑ d ∈ Ioc 0 N, Λ d * (d:ℝ)⁻¹

theorem totalLog_lower (N : ℕ) : (N:ℝ)*log N-N ≤ totalLog N := by
  induction N with
  | zero => simp [totalLog]
  | succ N ih =>
    have eq : totalLog (N+1)=totalLog N+log ((N:ℝ)+1) := sum_range_succ _ _
    by_cases zero : N = 0
    · simp [zero,totalLog]
    have pos : 0 < (N:ℝ) := by positivity
    have h := log_le_sub_one_of_pos (show 0 < ((N:ℝ)+1)/N by positivity)
    rw [log_div (by positivity) pos.ne'] at h
    have x := mul_le_mul_of_nonneg_right h pos.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ pos.ne'] at x
    rw [eq,Nat.cast_succ]
    linarith only [x,ih]

theorem totalLog_upper (N : ℕ) : totalLog N ≤ (N:ℝ)*log N := by
  have up : ∀ i ∈ range N, log ((i:ℝ)+1) ≤ log N := by
    intro i hi
    apply log_le_log (by positivity)
    exact_mod_cast mem_range.mp hi
  simpa [totalLog] using sum_le_sum up

theorem totalLog_sum (N : ℕ) : totalLog N = ∑ d ∈ Ioc 0 N, Λ d * (↑(N/d:ℕ):ℝ) := by
  have eq (i : ℕ) (hi : i ∈ range N) :
      log ((i:ℝ)+1) = ∑ d ∈ Ioc 0 N, if d ∣ i+1 then Λ d else 0 := by
    have facts : (Ioc 0 N).filter (fun d => d ∣ i+1) = (i+1).divisors := by
      ext d
      rw [mem_filter,mem_Ioc,Nat.mem_divisors]
      constructor
      · exact fun h => ⟨h.2,by omega⟩
      · exact fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega),(Nat.le_of_dvd (by omega) h.1).trans
          (mem_range.mp hi)⟩,h.1⟩
    rw [←sum_filter,facts,vonMangoldt_sum,Nat.cast_succ]
  rw [totalLog,sum_congr rfl eq,sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [←sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul,mul_comm]

theorem mangoldt_bound (np : 0 < N) : log N-1 ≤ mangoldt N ∧ mangoldt N ≤ log N+7 := by
  have pos : 0 < (N:ℝ) := by positivity
  have bounds (d : ℕ) (hd : d ∈ Ioc 0 N) :
      Λ d * (↑(N/d:ℕ):ℝ) ≤ (N:ℝ)*(Λ d * (d:ℝ)⁻¹) ∧
      (N:ℝ)*(Λ d * (d:ℝ)⁻¹) ≤ Λ d * (↑(N/d:ℕ):ℝ)+Λ d := by
    have dp := (mem_Ioc.mp hd).1
    have dv : 0 < (d:ℝ) := by positivity
    have low : (↑(N/d:ℕ):ℝ) ≤ (N:ℝ)/d := (le_div_iff₀ dv).mpr
      (by exact_mod_cast Nat.div_mul_le_self N d)
    have up : (N:ℝ)/d ≤ (↑(N/d:ℕ):ℝ)+1 := (div_le_iff₀ dv).mpr
      (by exact_mod_cast ((Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self (N/d))).le)
    rw [div_eq_mul_inv] at low up
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left low (vonMangoldt_nonneg (n:=d))],
      by linarith only [mul_le_mul_of_nonneg_left up (vonMangoldt_nonneg (n:=d))]⟩
  have low := sum_le_sum (s:=Ioc 0 N) fun d hd => (bounds d hd).1
  have up := sum_le_sum (s:=Ioc 0 N) fun d hd => (bounds d hd).2
  rw [←totalLog_sum,←Finset.mul_sum] at low
  rw [sum_add_distrib,←totalLog_sum,←Finset.mul_sum] at up
  have cheb := Chebyshev.psi_le_const_mul_self pos.le
  rw [Chebyshev.psi,Nat.floor_natCast] at cheb
  have l4 := log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
  unfold mangoldt
  constructor <;> apply (mul_le_mul_iff_right₀ pos).mp
  · linarith only [low,totalLog_lower N]
  · linarith only [up,totalLog_upper N,cheb,mul_le_mul_of_nonneg_right l4 pos.le]

theorem sharpBand (h : j ≤ k) :
    (j:ℝ)*weight (primes k \ primes j) ≤ (k:ℝ)-j+16 := by
  have sub : Ioc 0 (2^j:ℕ) ⊆ Ioc 0 (2^k) :=
    Ioc_subset_Ioc le_rfl (Nat.pow_le_pow_right (by decide) h)
  let U := primes k \ primes j
  have term (p : ℕ) (hp : p ∈ U) :
      p ∈ Ioc 0 (2^k:ℕ) \ Ioc 0 (2^j:ℕ) ∧
      ((j:ℝ)*log 2)*(p:ℝ)⁻¹ ≤ Λ p*(p:ℝ)⁻¹ := by
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp mem
    have lt : 2^j < p := lt_of_not_ge (fun e => miss (Nat.mem_primesLE.mpr ⟨e,pr⟩))
    have low := log_le_log (show 0 < (↑(2^j:ℕ):ℝ) by positivity)
      (Nat.cast_le.mpr lt.le : (↑(2^j:ℕ):ℝ) ≤ p)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at low
    refine ⟨mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨pr.pos,le⟩,fun e => lt.not_ge (mem_Ioc.mp e).2⟩,?_⟩
    rw [vonMangoldt_apply_prime pr]
    exact mul_le_mul_of_nonneg_right low (by positivity)
  have e := (sum_le_sum fun p hp => (term p hp).2).trans
    (sum_le_sum_of_subset_of_nonneg (fun p hp => (term p hp).1)
      (fun p _ _ => mul_nonneg vonMangoldt_nonneg (by positivity)))
  rw [←Finset.mul_sum,sum_sdiff_eq_sub sub] at e
  have x := (mangoldt_bound (N:=2^j) (by positivity)).1
  have y := (mangoldt_bound (N:=2^k) (by positivity)).2
  simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow,mangoldt] at x y
  have l := log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
  rw [log_inv] at l
  apply (mul_le_mul_iff_right₀ (log_pos (show (1:ℝ)<2 by norm_num))).mp
  unfold weight
  unfold U at e
  linarith only [e,x,y,l]

end
end Astra.Alphabet
