import V88.PackDigits
import Mathlib.Algebra.Order.Floor.Ring

/-! Any bounded sequence can be read one element at a time by integral
shifts, up to both errors simultaneously. -/
namespace V88.Pack
open Finset
noncomputable section

def digit (d : ℕ) (u : ℕ → ℝ) (i : ℕ) := ⌊(2:ℝ)^d*u i⌋

theorem small (d : ℕ) (u : ℕ → ℝ) (h : ∀ i, |u i| ≤ 1) (i : ℕ) :
    |(digit d u i:ℝ)| ≤ 2^d := by
  obtain ⟨hl,hr⟩ := abs_le.mp (h i)
  apply abs_le.mpr
  constructor
  · have hh : -((2:ℤ)^d) ≤ digit d u i := by
      apply Int.le_floor.mpr
      push_cast
      simpa using mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (2:ℝ)^d)
    exact_mod_cast hh
  · exact (Int.floor_le _).trans (mul_le_of_le_one_right (by positivity) hr)

def encode (L d t : ℕ) (u : ℕ → ℝ) := value L (digit d u) t / 2^d

theorem decode (k h t : ℕ) (hk : 0 < k)
    (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ 1) (j : ℕ) (hj : j < t) :
    let d := k+h+1
    let L := k+d
    ∃ (z : ℤ) (e : ℝ), |e| ≤ 1/2^(k+h) ∧
      u j = encode L d t u * 2^(L*j) + 2^k*z + e := by
  intro d L
  obtain ⟨z,e,hb,hr⟩ := read (L := L) (by omega) (small d u hu) j hj
  have he : |e| ≤ 1 := hb.trans ((div_le_one (by positivity : 0 < (2:ℝ)^L)).mpr
    (pow_le_pow_right₀ (by norm_num) (by omega)))
  let r := (2:ℝ)^d*u j - digit d u j
  have ht : |r| ≤ 1 := by
    have hl := Int.floor_le ((2:ℝ)^d*u j)
    have hh := Int.lt_floor_add_one ((2:ℝ)^d*u j)
    unfold r digit
    rw [abs_le]
    constructor <;> linarith
  refine ⟨-z,(r-e)/2^d,?_,?_⟩
  · rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^d)]
    apply (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ht he))
      (by positivity : 0 ≤ (2:ℝ)^d)).trans_eq
    unfold d
    rw [pow_succ]
    field_simp
    ring
  · unfold encode r
    rw [Int.cast_neg,div_mul_eq_mul_div,mul_comm _ ((2:ℝ)^(L*j)),hr]
    have hl : (2:ℝ)^L = 2^k*2^d := pow_add _ _ _
    rw [hl]
    field_simp
    ring

end
end V88.Pack
