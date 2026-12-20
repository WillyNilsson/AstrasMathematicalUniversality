module

public import Astra.RoundPairs
public import Astra.Puncture

/-!
# From a ball cover to an exact cover, and a sharp short example

Append all r-bit suffixes to each center. A distance s on the old
coordinates can be increased to r by choosing r-s new disagreements.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n m r k : ℕ}

theorem extendBand {C : Finset (Word n)} (cov : Covers r C) (k : ℕ) :
    ∃ D : Finset (Word (n+k)), D.card ≤ 2^k*C.card ∧
      ∀ x, ∃ y ∈ D, hammingDist x y ≤ r ∧ r ≤ hammingDist x y + (r-k) := by
  induction k with
  | zero =>
    refine ⟨C,by simp,?_⟩
    intro x
    obtain ⟨y,hy,h⟩ := cov x
    exact ⟨y,hy,h,by omega⟩
  | succ k ih =>
    obtain ⟨D,sz,cover⟩ := ih
    let f : ZMod 2 × Word (n+k) → Word (n+k+1) := fun p => extendBit p.1 p.2
    refine ⟨(univ ×ˢ D).image f,card_image_le.trans ?_,?_⟩
    · rw [card_product,card_univ,ZMod.card,pow_succ',mul_assoc]
      exact Nat.mul_le_mul_left _ sz
    intro x
    obtain ⟨y,hy,d,b⟩ := cover (puncture x)
    by_cases h : hammingDist (puncture x) y = r
    · refine ⟨extendBit (x 0) y,mem_image.mpr ⟨(x 0,y),mem_product.mpr ⟨mem_univ _,hy⟩,rfl⟩,?_⟩
      rw [distancePuncture]
      simp [h]
    · let z := x 0 + 1
      have ne : x 0 ≠ z := by simp [z]
      refine ⟨extendBit z y,mem_image.mpr ⟨(z,y),mem_product.mpr ⟨mem_univ _,hy⟩,rfl⟩,?_⟩
      rw [distancePuncture,firstExtend,punctureExtend,ite_eq_left ne]
      omega

theorem suffixCover {C : Finset (Word n)} (cov : Covers r C) :
    ∃ D : Finset (Word (n+r)), Exact r D ∧ D.card ≤ 2^r*C.card := by
  obtain ⟨D,h,c⟩ := extendBand cov r
  refine ⟨D,?_,h⟩
  intro x
  obtain ⟨y,hy,d,b⟩ := c x
  exact ⟨y,hy,by omega⟩

theorem ballUniv (n r : ℕ) : Covers r (univ : Finset (Word n)) := by
  intro x
  exact ⟨x,mem_univ _,by simp⟩

theorem suffixMinimum (n r : ℕ) :
    minimumSize (n+r) (Exact r) ≤ 2^r*minimumSize n (Covers r) := by
  obtain ⟨C,cov,sz⟩ := minimum_attained (ballUniv n r)
  obtain ⟨D,p,h⟩ := suffixCover cov
  exact ((minimum_le p).trans h).trans_eq (by rw [sz])

theorem suffixDensity (n r : ℕ) :
    exactDensity r (n+r)*volume n r ≤ (n+r).choose r * ballDensity r n := by
  have b : (minimumSize (n+r) (Exact r) : ℝ) ≤ 2^r*(minimumSize n (Covers r):ℝ) :=
    by exact_mod_cast suffixMinimum n r
  rw [exactDensity,ballDensity,pow_add]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right b
    (show (0:ℝ) ≤ ((n+r).choose r:ℝ)*volume n r by positivity)]

theorem exactTwoSandwich (m : ℕ) :
    ((m+2).choose 2:ℝ) / volume m 2 ≤ exactDensity 2 (m+2) ∧
    exactDensity 2 (m+2) ≤ ((m+2).choose 2:ℝ) / volume m 2 * ballDensity 2 m := by
  have p : 0 < volume m 2 := by
    unfold volume
    exact sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨0,mem_range.mpr (by decide),by simp⟩
  have p' : 0 < (volume m 2:ℝ) := by exact_mod_cast p
  constructor
  · obtain ⟨C,cov,sz⟩ := minimum_attained (exactUniv (show 2 ≤ m+2 by omega))
    have step := exactTwoVolumeFloor cov (by omega)
    rw [Nat.add_sub_cancel,sz] at step
    have bd : (2:ℝ)^(m+2) ≤ volume m 2 * (minimumSize (m+2) (Exact 2):ℝ) :=
      by exact_mod_cast step
    rw [exactDensity,div_le_div_iff₀ p' (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left bd (show (0:ℝ) ≤ (m+2).choose 2 by positivity)]
  · rw [div_mul_eq_mul_div,le_div_iff₀ p']
    exact suffixDensity m 2

theorem repetitionFive : Covers 2 ({0,1} : Finset (Word 5)) := by
  intro x
  have bit : ∀ a : ZMod 2, (if a ≠ 0 then 1 else 0 : ℕ)+(if a ≠ 1 then 1 else 0) = 1 :=
    by decide
  have sum : hammingDist x 0 + hammingDist x 1 = 5 := by
    simp only [hammingDist,card_filter,←sum_add_distrib,Pi.zero_apply,Pi.one_apply,bit]
    simp
  by_cases h : hammingDist x 0 ≤ 2
  · exact ⟨0,by simp,h⟩
  · exact ⟨1,by simp,by omega⟩

theorem exactTwoSeven : minimumSize 7 (Exact 2) = 8 := by
  obtain ⟨C,cov,sz⟩ := minimum_attained (exactUniv (show 2 ≤ 7 by decide))
  have floor := exactTwoVolumeFloor cov (by decide)
  rw [sz] at floor
  change 128 ≤ 16 * minimumSize 7 (Exact 2) at floor
  have up := (suffixMinimum 5 2).trans (Nat.mul_le_mul_left _ (minimum_le repetitionFive))
  have small : ({0,1} : Finset (Word 5)).card ≤ 2 :=
    (card_insert_le _ _).trans_eq (by simp)
  have bd : minimumSize 7 (Exact 2) ≤ 8 := up.trans (Nat.mul_le_mul_left _ small)
  omega

end
end Astra.Hamming
