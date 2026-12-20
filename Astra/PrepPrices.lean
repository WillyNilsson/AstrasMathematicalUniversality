module

public import Astra.PrepCover
public import Astra.Suffix

/-!
# Prices for the repaired quaternary construction

We normalize common bounds by twice the volume. This avoids
subtraction and keeps the finite certificates entirely integral.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n j p d : ℕ}

theorem sphereDouble (n : ℕ) : 2*n.choose 2 + n = n*n := by
  by_cases h : n = 0
  · subst n;decide
  have hh := Nat.choose_succ_right_eq n 1
  rw [Nat.choose_one_right] at hh
  change n.choose 2 * 2 = _ at hh
  rw [mul_comm,hh,←Nat.mul_succ,show (n-1).succ = n by omega]

theorem ballDouble (n : ℕ) : 2 * volume n 2 = n*(n+1)+2 := by
  have h := sphereDouble n
  rw [volume,sum_range_succ,sum_range_succ,sum_range_one,Nat.choose_zero_right,Nat.choose_one_right]
  linarith only [h]

theorem densityPairCost {B : ℕ} (pos : 0 < B) {C : Finset (Word n)} (cov : Exact 2 C)
    (bound : C.card * B ≤ 2*2^n) :
    exactDensity 2 n ≤ (2:ℝ)*n.choose 2/B ∧
    ballDensity 2 n ≤ (2:ℝ)*volume n 2/B := by
  have price (k : ℕ) (h : k ≤ C.card) (v : ℕ) :
      (k:ℝ)*v/2^n ≤ 2*v/B := by
    have nat : k*v*B ≤ 2*v*2^n := by
      linarith only [Nat.mul_le_mul_right v ((Nat.mul_le_mul_right B h).trans bound)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast nat
  exact ⟨price _ (minimum_le cov) _,price _ (minimum_le cov.covers) _⟩

theorem prepPrices (fit : prepLength j ≤ n) :
    exactDensity 2 n ≤ (2:ℝ)*n.choose 2/(prepBase j)^2 ∧
    ballDensity 2 n ≤ (2:ℝ)*volume n 2/(prepBase j)^2 := by
  obtain ⟨_,cov,h⟩ := prepCover fit
  have b := densityPairCost (by unfold prepBase;positivity) cov h
  push_cast at b
  exact b

theorem prep1072 :
    exactDensity 2 1072 ≤ (71757:ℝ)/65536 ∧
    ballDensity 2 1072 ≤ (575129:ℝ)/524288 := by
  have h := prepPrices (j:=4) (n:=1072) (by decide)
  have ex : Nat.choose 1072 2 = 574056 := by
    rw [Nat.choose_two_right]
  have ba : volume 1072 2 = 575129 := by
    rw [volume,sum_range_succ,sum_range_succ,sum_range_one,Nat.choose_zero_right,Nat.choose_one_right,ex]
  rw [ex,ba,show prepBase 4=1024 by decide] at h
  constructor
  · exact h.1.trans (by norm_num)
  · exact h.2.trans (by norm_num)

end
end Astra.Hamming
