import V88.WeightOptimal

/-! Multiplicative rounding of all positive weights. The offset
depends only on the expression, even with unused leaves. -/
namespace V88.Stable
open Finset
noncomputable section

variable {ι : Type*} [Fintype ι]

def overhead (a : ι → ℝ) := ∑ i, (a i)⁻¹
def mult (a : ι → ℝ) (n : ℕ) (i : ι) := ⌈n*a i⌉₊
def bill (a : ι → ℝ) (n : ℕ) (u : ι → ℝ) := ∑ i, (mult a n i:ℝ)*u i

theorem over_nonneg {a : ι → ℝ} (pos : ∀ i, 0 ≤ a i) :
    0 ≤ overhead a := sum_nonneg fun i _ => inv_nonneg.mpr (pos i)

theorem ceil_rate {a : ι → ℝ} (pos : ∀ i, 0 ≤ a i) (n : ℕ) (i : ι) :
    (mult a n i:ℝ) ≤ ((n:ℝ)+overhead a)*a i := by
  rcases (pos i).eq_or_lt with h|h
  · simp [mult,← h]
  have v : (a i)⁻¹ ≤ overhead a := single_le_sum (f := fun i => (a i)⁻¹)
    (fun j _ => inv_nonneg.mpr (pos j)) (mem_univ i)
  have l := mul_le_mul_of_nonneg_right v h.le
  rw [inv_mul_cancel₀ h.ne'] at l
  exact (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) h.le)).le.trans (by linarith)

theorem relative {a : ι → ℝ} (pos : ∀ i, 0 ≤ a i) (n : ℕ)
    (u : ι → ℝ) (nn : ∀ i, 0 ≤ u i) :
    n*(∑ i, a i*u i) ≤ bill a n u ∧
    bill a n u ≤ (n+overhead a)*(∑ i, a i*u i) := by
  unfold bill
  rw [mul_sum,mul_sum]
  simp only [← mul_assoc]
  exact ⟨sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (Nat.le_ceil _) (nn i)),
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (ceil_rate pos n i) (nn i))⟩

end
end V88.Stable
