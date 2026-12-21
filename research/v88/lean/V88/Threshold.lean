import V88.Congruence

/-!
Here is a simple certificate for which exceptional sets have to be kept.
It works with different dimensions, heights and local testing radii.
Reduce all the scalar numerators in a single modular system.
-/

open Finset Real

noncomputable section

namespace V88.Block

variable {ι J Y : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- If local errors have log bounds bᵢ − dᵢ and the cheap blocks have log bounds bᵢ,
it suffices to cover the sets whose total d is at most the entire log budget.
The bound is real and need not be rounded to an equal-block cutoff. -/
theorem threshold (b d δ : ι → ℝ) (M k : ℝ) (hM : 0 ≤ M) (price : M ≤ exp k)
    (nonneg : ∀ i, 0 ≤ δ i) (cut : ∀ i, δ i ≤ exp (b i - d i)) (s : Finset ι)
    (large : k + ∑ i, b i < ∑ i ∈ s, d i) :
    M * ∏ i, s.piecewise δ (fun j => exp (b j)) i < 1 := by
  have cmp (i) : s.piecewise δ (fun j => exp (b j)) i ≤
      exp (b i - if i ∈ s then d i else 0) := by
    by_cases h : i ∈ s
    · simpa [h] using cut i
    · simp [h]
  have pos (i) : 0 ≤ s.piecewise δ (fun j => exp (b j)) i := by
    by_cases h : i ∈ s
    · simpa [h] using nonneg i
    · simpa [h] using (exp_pos (b i)).le
  calc _ ≤ exp k * ∏ i, exp (b i - if i ∈ s then d i else 0) := by
            exact mul_le_mul price (prod_le_prod₀ (fun i _ => pos i) (fun i _ => cmp i))
              (prod_nonneg fun i _ => pos i) (le_trans hM price)
       _ < 1 := by
            rw [← exp_sum, ← exp_add, sum_sub_distrib, sum_ite_mem_eq, exp_lt_one_iff]
            linarith

/-- Bounded remainders preserve the error bound with the same modulus. -/
theorem reduce (U : J → Y → ℤ) (x E : Y → ℤ) {m : ℕ} (hm : 0 < m)
    (approx : ∃ (k : J → ℤ) (w : Y → ℤ), ∀ y,
      |x y - (∑ j, k j * U j y + w y * m)| ≤ E y) :
    ∃ (k : J → ℤ) (w : Y → ℤ), (∀ j, 0 ≤ k j ∧ k j < m) ∧
      ∀ y, |x y - (∑ j, k j * U j y + w y * m)| ≤ E y := by
  obtain ⟨k, w, bound⟩ := approx
  have pos : 0 < (m : ℤ) := by exact_mod_cast hm
  refine ⟨fun j => k j % m, fun y => w y + ∑ j, (k j / m) * U j y,
    fun j => ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩, ?_⟩
  intro y
  have eq : ∑ j, k j % (m : ℤ) * U j y + (w y + ∑ j, (k j / m) * U j y) * m =
      ∑ j, k j * U j y + w y * m := by
    rw [add_mul, add_comm (w y * _), ← add_assoc, sum_mul, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have h := Int.emod_add_mul_ediv (k j) m
    linear_combination U j y * h
  simpa only [eq] using bound y

end V88.Block
