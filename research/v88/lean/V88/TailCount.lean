import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max

/-! Finite layer cake using arbitrary real weights, without integration. -/

noncomputable section
namespace V88.Readings

open Finset
open scoped Classical

variable {ι : Type} (w : ι → ℝ)

def high (s : Finset ι) (t : ℝ) : Finset ι := s.filter (fun i => t < w i)
def up (s : Finset ι) : ℝ := ∑ i ∈ s, max (w i) 0

theorem peel {s : Finset ι} {d : ℝ} (hd : 0 ≤ d)
    (small : ∀ i ∈ s, 0 < w i → d ≤ w i) :
    up w s = (high w s 0).card*d + up (fun i => w i-d) s := by
  have sm : ((high w s 0).card : ℝ)*d = ∑ _i ∈ high w s 0, d := by simp
  rw [sm]
  unfold up high
  rw [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases h : 0 < w i
  · rw [ite_eq_left h, max_eq_left h.le, max_eq_left (sub_nonneg.mpr (small i hi h))]
    linarith
  rw [ite_eq_right h, max_eq_right (not_lt.mp h),
      max_eq_right (sub_nonpos.mpr ((not_lt.mp h).trans hd)), add_zero]

theorem high_shift (s : Finset ι) (d t : ℝ) :
    high (fun i => w i-d) s t = high w s (t+d) := by
  apply Finset.ext
  intro i
  simp only [high, mem_filter, lt_sub_iff_add_lt]

theorem up_le_aux (s t : Finset ι) (n : ℕ)
    (bd : (high w (s ∪ t) 0).card ≤ n)
    (h : ∀ x : ℝ, 0 ≤ x → (high w s x).card ≤ (high w t x).card) :
    up w s ≤ up w t := by
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    rcases (high w (s ∪ t) 0).eq_empty_or_nonempty with hem|hne
    · have h0 : up w s = 0 := by
        apply sum_eq_zero
        intro i hi
        apply max_eq_right
        by_contra! hwi
        have hmem : i ∈ high w (s ∪ t) 0 := mem_filter.mpr ⟨mem_union_left _ hi,hwi⟩
        rw [hem] at hmem
        exact notMem_empty _ hmem
      rw [h0]
      exact sum_nonneg (fun _ _ => le_max_right _ _)
    obtain ⟨j,hj,least⟩ := (high w (s ∪ t) 0).exists_min_image w hne
    have hjp := (mem_filter.mp hj).2
    have hs (i) (hi : i ∈ s) (hp : 0 < w i) := least i (mem_filter.mpr ⟨mem_union_left _ hi,hp⟩)
    have ht (i) (hi : i ∈ t) (hp : 0 < w i) := least i (mem_filter.mpr ⟨mem_union_right _ hi,hp⟩)
    have shrink : high w (s ∪ t) (w j) ⊂ high w (s ∪ t) 0 := by
      constructor
      · intro i hi
        obtain ⟨hu,hw⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hu,hjp.trans hw⟩
      intro sub
      exact lt_irrefl _ (mem_filter.mp (sub hj)).2
    have lt := lt_of_lt_of_le (card_lt_card shrink) bd
    rw [peel w hjp.le hs, peel w hjp.le ht]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h 0 le_rfl) hjp.le
    apply ih _ lt
    · rw [high_shift, zero_add]
    intro x hx
    rw [high_shift, high_shift]
    exact h _ (add_nonneg hx hjp.le)

theorem up_le (s t : Finset ι)
    (h : ∀ x : ℝ, 0 ≤ x → (high w s x).card ≤ (high w t x).card) :
    up w s ≤ up w t := up_le_aux w s t _ le_rfl h

theorem up_eq (s t : Finset ι)
    (h : ∀ x : ℝ, 0 ≤ x → (high w s x).card = (high w t x).card) :
    up w s = up w t := le_antisymm
  (up_le w s t fun x hx => (h x hx).le) (up_le w t s fun x hx => (h x hx).ge)

end V88.Readings
