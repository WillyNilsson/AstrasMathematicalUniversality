module

public import Mathlib.NumberTheory.Primorial
public import Astra.Counting

/-!
# An elementary estimate for one band of primes

The binomial coefficient bound for primes in (x,2x] gives a bound for
the sum of reciprocals. The width is chosen to keep this sum at most
one sixth. This estimate is used only for choosing coloring alphabets.
-/
@[expose] public section

namespace Astra.Alphabet
open Finset
open scoped Classical
noncomputable section

variable {i j k t : ℕ} {S T : Finset ℕ}

def primes (k : ℕ) := Nat.primesLE (2^k)
def weight (S : Finset ℕ) : ℝ := ∑ p ∈ S, (p:ℝ)⁻¹

theorem mono (h : i ≤ j) : primes i ⊆ primes j :=
  Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) h)

theorem weight_mono (h : S ⊆ T) : weight S ≤ weight T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

theorem weight_sub (h : S ⊆ T) : weight (T \ S) = weight T - weight S :=
  sum_sdiff_eq_sub h

theorem bandCard (k : ℕ) : k * (primes (k+1) \ primes k).card ≤ 2^k+2^k := by
  let L := primes (k+1) \ primes k
  let x := 2^k
  have eq : L = (Ico (x+1) (x+x+1)).filter Nat.Prime := by
    ext p
    simp only [L,primes,Nat.mem_primesLE,mem_sdiff,mem_filter,mem_Ico,
      show 2^(k+1)=x+x by unfold x;rw [pow_succ];omega]
    unfold x
    by_cases h : p.Prime <;> simp [h]
    omega
  have low : (2^k)^L.card ≤ ∏ p ∈ L, p := by
    rw [←prod_const]
    apply prod_le_prod
    intro p hp
    rw [eq] at hp
    exact (Nat.le_succ _).trans (mem_Ico.mp (mem_filter.mp hp).1).1
  have up : ∏ p ∈ L, p ≤ (x+x).choose x := by
    have e := primorial_add_le (le_refl x)
    rw [primorial_add,←eq] at e
    exact Nat.le_of_mul_le_mul_left e (primorial_pos _)
  have bound := low.trans (up.trans (Nat.choose_le_two_pow _ _))
  rw [←pow_mul] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

theorem oneBand (k : ℕ) : (k:ℝ)*weight (primes (k+1) \ primes k) ≤ 2 := by
  let L := primes (k+1) \ primes k
  have w : weight L ≤ (L.card:ℝ) * ((2:ℝ)^k)⁻¹ := by
    have one (p : ℕ) (hp : p ∈ L) : (p:ℝ)⁻¹ ≤ ((2:ℝ)^k)⁻¹ := by
      have u := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
      have v : 2^k < p := lt_of_not_ge (fun e => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨e,u⟩))
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity)
        (show (2:ℝ)^k ≤ p by exact_mod_cast v.le)
    exact (sum_le_sum one).trans_eq (by simp)
  have e : (k:ℝ)*L.card ≤ 2^k+2^k := by exact_mod_cast bandCard k
  apply (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg k)).trans
  rw [←mul_assoc,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith

theorem fullBand (j t : ℕ) :
    (j:ℝ) * weight (primes (j+t) \ primes j) ≤ 2*(t:ℝ) := by
  rw [weight_sub (mono (by omega))]
  induction t with
  | zero => simp
  | succ t ih =>
    have step := oneBand (j+t)
    have w : 0 ≤ weight (primes (j+t+1) \ primes (j+t)) :=
      sum_nonneg (fun _ _ => by positivity)
    have v := mul_le_mul_of_nonneg_right
      (show (j:ℝ) ≤ ((j+t:ℕ):ℝ) by exact_mod_cast (show j ≤ j+t by omega)) w
    rw [weight_sub (mono (by omega))] at step v
    rw [Nat.cast_succ,←Nat.add_assoc]
    linarith only [ih,step,v]

theorem thinBand (hk : 13 ≤ k) (s : S ⊆ primes k) :
    weight (S \ (S ∩ primes (k-k/13))) ≤ 1/6 := by
  let j := k-k/13
  have sub : S \ (S ∩ primes j) ⊆ primes k \ primes j := by
    intro x h
    obtain ⟨hx,no⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨s hx,fun e => no (mem_inter.mpr ⟨hx,e⟩)⟩
  have band := fullBand j (k/13)
  rw [show j+k/13=k by unfold j;omega] at band
  have p : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by unfold j;omega)
  have e : 12*((k/13:ℕ):ℝ) ≤ j := by exact_mod_cast (show 12*(k/13) ≤ j by unfold j;omega)
  apply (weight_mono sub).trans
  apply (mul_le_mul_iff_right₀ p).mp
  linarith only [e,band]

theorem primesCard (s : S ⊆ primes k) : S.card ≤ 2^k := by
  have sub : S ⊆ Ioc 0 (2^k) := by
    intro p h
    obtain ⟨e,u⟩ := Nat.mem_primesLE.mp (s h)
    exact mem_Ioc.mpr ⟨u.pos,e⟩
  exact (card_le_card sub).trans_eq (by simp)

end
end Astra.Alphabet
