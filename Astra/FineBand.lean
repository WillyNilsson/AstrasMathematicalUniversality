module

public import Astra.Mangoldt
public import Astra.Sieve

/-!
# Bands for a finer interval sieve

Index i corresponds to the exponent i/8. At a band change increase
the index by one. The error budget at the smaller endpoint pays for
this. Inside one band division uses the index i−8.
-/
@[expose] public section

namespace Astra.Alphabet.Fine
open Finset
open scoped Classical
noncomputable section

variable {k i j H : ℕ} {S T : Finset ℕ}

def cap (i : ℕ) := min i 40

def next (k i : ℕ) := k - (k/(cap i+1)+64)

def budget (H k i : ℕ) : ℝ := 2^(H+(k/8+3)*i)

theorem step (big : 1000000 ≤ k) (start : 2 ≤ i) :
    next k i < k ∧ k ≤ 2*next k i ∧
    k + 63*(i+1) ≤ (k-next k i)*(i+1) ∧
    100*(cap i)*(k-next k i+16) ≤ 101*next k i := by
  let d := cap i
  have two : 2 ≤ d := by unfold d cap;omega
  have forty : d ≤ 40 := by unfold d cap;omega
  have upto : d ≤ i := by unfold d cap;omega
  let x := k/(d+1)
  have low : x*(d+1) ≤ k := Nat.div_mul_le_self k _
  have high : k < (x+1)*(d+1) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  have scale : 3*x ≤ k := by
    have := (Nat.mul_le_mul_left x (show 3 ≤ d+1 by omega)).trans low
    omega
  change k-(x+64) < k ∧ k ≤ 2*(k-(x+64)) ∧ k + 63*(i+1) ≤
    (k-(k-(x+64)))*(i+1) ∧ 100*d*(k-(k-(x+64))+16) ≤ 101*(k-(x+64))
  rw [Nat.sub_sub_self (show x+64 ≤ k by omega)]
  refine ⟨by omega,by omega,?_,?_⟩
  · have u := high.trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_succ upto))
    linarith only [u]
  · have eq := Nat.sub_add_cancel (show x+64 ≤ k by omega)
    linarith only [eq,big,low,forty,scale]

theorem band (big : 1000000 ≤ k) (start : 2 ≤ i) (s : S ⊆ primes k) :
    100*(cap i:ℝ)*weight (S \ (S ∩ primes (next k i))) ≤ 101 := by
  obtain ⟨lt,half,_,small⟩ := step big start
  let j := next k i
  have jp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < next k i by omega)
  have sub : S \ (S ∩ primes j) ⊆ primes k \ primes j := by
    intro x h
    obtain ⟨hx,no⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨s hx,fun e => no (mem_inter.mpr ⟨hx,e⟩)⟩
  have h := (mul_le_mul_of_nonneg_left (weight_mono sub) jp.le).trans (sharpBand lt.le)
  have b : 100*(cap i:ℝ)*((k:ℝ)-j+16) ≤ 101*j := by
    rw [←Nat.cast_sub lt.le]
    exact_mod_cast small
  apply (mul_le_mul_iff_right₀ jp).mp
  change (j:ℝ)*(100*(cap i:ℝ)*weight (S \ (S ∩ primes j))) ≤ _
  linarith only [b,mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 100*cap i by positivity)]

theorem outer (big : 1000000 ≤ k) (start : 2 ≤ i) (H : ℕ) :
    4 * budget H (next k i) (i+1) ≤ budget H k i := by
  obtain ⟨lt,_,ineq,_⟩ := step big start
  let j := next k i
  have e : 2 + (H+(j/8+3)*(i+1)) ≤ H+(k/8+3)*i := by
    have lo := Nat.mul_le_mul_right (i+1) (show 8*(j/8) ≤ j by omega)
    have hi := Nat.mul_le_mul_right i (show k ≤ 8*(k/8)+7 by omega)
    rw [Nat.sub_mul] at ineq
    have le := Nat.mul_le_mul_right (i+1) lt.le
    have u : k+63*(i+1)+j*(i+1) ≤ k*(i+1) := Nat.add_le_of_le_sub le ineq
    linarith only [lo,hi,u,Nat.zero_le i]
  unfold budget
  rw [show (4:ℝ)=2^2 by norm_num,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) e

theorem inner (high : 10 ≤ i) (s : S ⊆ primes k) (H : ℕ) :
    (S.card:ℝ) * (budget H k (i-8) + 100) ≤ budget H k i/2 := by
  have e : (S.card:ℝ) ≤ 2^k := by exact_mod_cast primesCard s
  have c : 1 ≤ budget H k (i-8) := one_le_pow₀ (by norm_num)
  have le : k+8+(H+(k/8+3)*(i-8)) ≤ H+(k/8+3)*i := by
    have t := congrArg (fun x => (k/8+3)*x) (Nat.sub_add_cancel (show 8 ≤ i by omega))
    rw [Nat.mul_add] at t
    omega
  have b : (2:ℝ)^k * 2^8 * budget H k (i-8) ≤ budget H k i := by
    unfold budget
    rw [←pow_add,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) le
  apply (mul_le_mul_of_nonneg_right e (by linarith only [c] :
    0 ≤ budget H k (i-8)+100)).trans
  linarith only [mul_le_mul_of_nonneg_left c (show (0:ℝ) ≤ 2^k by positivity),b,
    show (0:ℝ) ≤ 2^k by positivity]

end
end Astra.Alphabet.Fine
