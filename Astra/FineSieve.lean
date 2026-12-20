module

public import Astra.SignedSieve

/-!
# An interval sieve with separate upper and lower bounds

The outer induction is on the dyadic limit. After taking out the
smaller primes, each division within the remaining band reduces
the precision index by eight. At the smallest indices an upper
bound follows by ignoring the last band altogether.
-/
@[expose] public section

namespace Astra.Alphabet.Fine
open Finset
open scoped Classical
noncomputable section

variable {a b k i p H : ℕ} {S T U : Finset ℕ} {σ A : ℝ}

theorem firstUpper (start : 2 ≤ i) (early : i < 10) (big : 1000000 ≤ k)
    (small : Side H (next k i) (i+1) 1 (upper (i+1))) :
    Side H k i 1 (upper i) := by
  intro S s a b ab
  let T := S ∩ primes (next k i)
  have sub : T ⊆ S := inter_subset_left
  have d : density T - density S ≤ density T*weight (S \ T) := by
    have eq : density (S \ T) * density T = density S := prod_sdiff sub
    linarith only [mul_le_mul_of_nonneg_right (weightBound (S \ T)) (density_nonneg T),eq]
  have e := upper_rec start
  rw [initial (show i-8 < 19 by omega)] at e
  have u := combine start big s (by norm_num : (0:ℝ) ≤ 1) (limits i).2.2.1 e
  have x := small T inter_subset_right a b ab
  have lo : ((survivors S a b).card:ℝ) ≤ (survivors T a b).card :=
    by exact_mod_cast card_le_card (survivors_anti sub a b)
  have nn := sub_nonneg.mpr (Nat.cast_le.mpr ab : (a:ℝ) ≤ b)
  unfold err at x ⊢
  unfold T at d x lo
  linarith only [lo,x,mul_le_mul_of_nonneg_left u nn,mul_le_mul_of_nonneg_left d nn,
    outer big start H,show 0 ≤ budget H k i by unfold budget;positivity]

def sufficient (H : ℕ) := ∀ t < 1000000, 2^t ≤ H

theorem exists_reserve : ∃ H, sufficient H := by
  refine ⟨∑ t ∈ range 1000000, 2^t,fun t ht => ?_⟩
  exact single_le_sum (f:=fun a => (2:ℕ)^a) (fun _ _ => Nat.zero_le _) (mem_range.mpr ht)

theorem bottom (huge : sufficient H) (sm : k < 1000000) (sign : |σ| ≤ 1)
    (nn : 0 ≤ A) : Side H k i σ A := by
  intro S s a b ab
  have u := small_error (S:=S) (fun _ h => (Nat.mem_primesLE.mp (s h)).2) ab
  have e : S.card ≤ H+(k/8+3)*i := by
    exact ((primesCard s).trans (huge k sm)).trans (Nat.le_add_right _ _)
  have v : (2:ℝ)^S.card ≤ budget H k i := pow_le_pow_right₀ (by norm_num) e
  have w := mul_nonneg (mul_nonneg nn (sub_nonneg.mpr (Nat.cast_le.mpr ab : (a:ℝ) ≤ b)))
    (density_nonneg S)
  have t := le_abs_self (σ*err S a b)
  rw [abs_mul] at t
  exact (t.trans (mul_le_of_le_one_left (abs_nonneg _) sign)).trans (by linarith only [u,v,w])

theorem squeeze (huge : sufficient H) (k i : ℕ) (start : 2 ≤ i) :
    Side H k i (-1) (lower i) ∧ Side H k i 1 (upper i) := by
  induction k using Nat.strong_induction_on generalizing i with
  | ind k smaller =>
    by_cases sm : k < 1000000
    · exact ⟨bottom huge sm (by norm_num) (limits i).1,
        bottom huge sm (by norm_num) (limits i).2.2.1⟩
    have big : 1000000 ≤ k := by omega
    induction i using Nat.strong_induction_on with
    | ind i prev =>
      obtain ⟨lo,hi⟩ := smaller (next k i) (step big start).1 (i+1) (by omega)
      constructor
      · by_cases early : i < 19
        · rw [initial early]
          exact trivial_lower _ _ _
        have high : 10 ≤ i := by omega
        have d := (prev (i-8) (by omega) (by omega)).2
        refine winStep high big (by norm_num) (limits (i-8)).2.2.1 (limits (i-8)).2.2.2
          (limits i).1 (lower_rec (by omega)) lo ?_
        rw [neg_neg]
        exact d
      · by_cases early : i < 10
        · exact firstUpper start early big hi
        have d := (prev (i-8) (by omega) (by omega)).1
        exact winStep (by omega) big (by norm_num) (limits (i-8)).1 (limits (i-8)).2.1
          (limits i).2.2.1 (upper_rec start) hi d

theorem lower_estimate (huge : sufficient H) (s : S ⊆ primes k) (ab : a ≤ b) :
    ((b:ℝ)-a)*density S/100 ≤ ((survivors S a b).card:ℝ) + budget H k 19 := by
  have u := (squeeze huge k 19 (by decide)).1 S s a b ab
  have p := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ab : (a:ℝ) ≤ b)) (density_nonneg S)
  unfold err at u
  linarith only [u,mul_le_mul_of_nonneg_right target p]

end
end Astra.Alphabet.Fine
