import V88.SparseCuts
import Mathlib.Tactic.LinearCombination

/-! Modulo primes away from fixed determinants, two distinct
coefficient forms cannot vanish at the same primitive point.
The logarithmic losses still admit an upper bound without separation. -/
namespace V88.Mixture
open Real Finset
noncomputable section

theorem separate {K : Type} [Field K] {a b c d u v : K}
    (huv : u ≠ 0 ∨ v ≠ 0) (hd : a*d-b*c ≠ 0)
    (h : a*u+b*v = 0) : c*u+d*v ≠ 0 := by
  intro k
  rcases huv with he|he
  · apply mul_ne_zero hd he
    linear_combination d*h - b*k
  · apply mul_ne_zero hd he
    linear_combination a*k - c*h

def loss (x : ℝ) := log (1/(1-x))

theorem below {x : ℝ} (h : x < 1) : x ≤ loss x := by
  rw [loss,one_div,log_inv]
  linarith [log_le_sub_one_of_pos (sub_pos.mpr h)]

theorem above {x a : ℝ} (hx : 0 ≤ x) (h : x ≤ a) (ha : a < 1) :
    loss x ≤ (1-a)⁻¹*x := by
  have he : 0 < 1-x := by linarith
  calc
    _ ≤ 1/(1-x)-1 := log_le_sub_one_of_pos (by positivity)
    _ = x/(1-x) := by field_simp; ring
    _ ≤ x/(1-a) := by gcongr
    _ = _ := by rw [div_eq_mul_inv,mul_comm]

variable {ι κ : Type} [DecidableEq ι]

theorem exchange (I : Finset ι) (P : Finset κ)
    (w : ι → ℝ) (r : κ → ℝ) (lost : κ → Finset ι)
    (sub : ∀ p ∈ P, lost p ⊆ I) :
    ∑ p ∈ P, (∑ i ∈ lost p, w i)*r p =
      ∑ i ∈ I, w i * ∑ p ∈ P with i ∈ lost p, r p := by
  simp_rw [sum_filter,mul_sum]
  rw [sum_comm (s := I)]
  apply sum_congr rfl
  intro p hp
  rw [sum_mul]
  simp_rw [mul_ite,mul_zero,← sum_filter]
  congr 1
  ext i
  rw [mem_filter]
  exact ⟨fun hi => ⟨sub p hp hi, hi⟩, And.right⟩

theorem small_groups (I : Finset ι) (P : Finset κ)
    (w : ι → ℝ) (r : κ → ℝ) (lost : κ → Finset ι)
    (sub : ∀ p ∈ P, lost p ⊆ I)
    (pos : ∀ i ∈ I, 0 ≤ w i) (hp : ∀ p ∈ P, 0 ≤ r p)
    {a b L : ℝ} (ha : a < 1) (hl : 0 ≤ L)
    (budget : ∑ i ∈ I, w i ≤ b)
    (cap : ∀ p ∈ P, ∑ i ∈ lost p, w i ≤ a)
    (ht : ∀ i ∈ I, ∑ p ∈ P with i ∈ lost p, r p ≤ L) :
    ∑ p ∈ P, loss (∑ i ∈ lost p, w i)*r p ≤ (1-a)⁻¹*b*L := by
  have he : 0 < 1-a := sub_pos.mpr ha
  calc
    _ ≤ ∑ p ∈ P, (1-a)⁻¹*(∑ i ∈ lost p, w i)*r p := by
      exact sum_le_sum fun p h =>
        mul_le_mul_of_nonneg_right (above (sum_nonneg (fun i hi =>
          pos i (sub p h hi))) (cap p h) ha) (hp p h)
    _ = (1-a)⁻¹*∑ i ∈ I, w i * ∑ p ∈ P with i ∈ lost p, r p := by
      simp_rw [mul_assoc]
      rw [← mul_sum, exchange I P w r lost sub]
    _ ≤ (1-a)⁻¹*∑ i ∈ I, w i*L := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (ht i hi) (pos i hi)) (by positivity)
    _ ≤ _ := by rw [← sum_mul,← mul_assoc]; gcongr

theorem separated_groups (I : Finset ι) (P : Finset κ)
    (w : ι → ℝ) (r : κ → ℝ) (lost : κ → Finset ι)
    (sub : ∀ p ∈ P, lost p ⊆ I) (single : ∀ p ∈ P, (lost p).card ≤ 1) :
    ∑ p ∈ P, loss (∑ i ∈ lost p, w i)*r p =
      ∑ i ∈ I, loss (w i) * ∑ p ∈ P with i ∈ lost p, r p := by
  rw [← exchange I P (fun i => loss (w i)) r lost sub]
  refine sum_congr rfl fun p hp => ?_
  rcases Nat.eq_zero_or_pos (lost p).card with he|he
  · rw [card_eq_zero.mp he]
    simp [loss]
  · obtain ⟨i,hi⟩ := card_eq_one.mp (Nat.le_antisymm (single p hp) he)
    rw [hi]
    simp

end
end V88.Mixture
