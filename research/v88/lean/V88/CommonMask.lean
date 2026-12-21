import V88.PlaceBalance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Simultaneous control of a list of correlated measurements using one
mask, from the sum of the relative squared energies. -/

namespace V88.Ports

open Finset
open scoped Classical

variable {J M : Type*} [Fintype J] [Fintype M] [Nonempty M]

/-- Every input has positive energy, but a contraction can give zero.
No independence between the terms j is required. -/
theorem one_mask (e : M → J → ℝ) (cost : J → ℝ) (q : ℝ)
    (nn : ∀ s j, 0 ≤ e s j) (pos : ∀ j, 0 < cost j)
    (avg : ∀ j, (∑ s, e s j) ≤ Fintype.card M * q * cost j) :
    ∃ s, ∀ j, e s j ≤ cost j * (Fintype.card J * q) := by
  let f (s : M) (j : J) := e s j / cost j
  have up : ∑ s, ∑ j, f s j ≤ ∑ _s : M, (Fintype.card J : ℝ) * q := by
    rw [sum_comm]
    have h (j : J) : ∑ s, f s j ≤ Fintype.card M * q := by
      unfold f
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul, ← div_eq_mul_inv]
      exact (div_le_iff₀ (pos j)).mpr (avg j)
    apply (sum_le_sum (s := univ) (fun j _ => h j)).trans
    simp only [sum_const, card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le (univ_nonempty (α := M)) up
  refine ⟨s, fun j => ?_⟩
  have h := (single_le_sum (f := f s)
    (fun i _ => div_nonneg (nn s i) (pos i).le) (mem_univ j)).trans hs
  exact (div_le_iff₀' (pos j)).mp h

end V88.Ports
