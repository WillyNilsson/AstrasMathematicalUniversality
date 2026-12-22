import V88.TailCount

/-! A rank comparison at all thresholds gives an inequality of basis
weights. A comparison only below a cutoff gives equality after clipping. -/

namespace V88.Readings

open Finset
open scoped Classical

variable {ι : Type} (w : ι → ℝ)

theorem weighted_le (s t : Finset ι) (card : s.card = t.card)
    (h : ∀ x : ℝ, (high w s x).card ≤ (high w t x).card) :
    ∑ i ∈ s, w i ≤ ∑ i ∈ t, w i := by
  rcases (s ∪ t).eq_empty_or_nonempty with hem|hne
  · obtain ⟨rfl,rfl⟩ := union_eq_empty.mp hem
    simp
  obtain ⟨j,_,hj⟩ := (s ∪ t).exists_min_image w hne
  have shift (U : Finset ι) (hu : U ⊆ s ∪ t) :
      up (fun i => w i-w j) U = (∑ i ∈ U, w i) - U.card*w j := by
    calc
      _ = ∑ i ∈ U, (w i-w j) :=
        sum_congr rfl fun i hi => max_eq_left (sub_nonneg.mpr (hj i (hu hi)))
      _ = _ := by rw [sum_sub_distrib]; simp
  have he := up_le (fun i => w i-w j) s t (by
    intro x _
    rw [high_shift, high_shift]
    exact h _)
  rw [shift s subset_union_left, shift t subset_union_right, card] at he
  linarith

theorem clip_eq (s t : Finset ι) (card : s.card = t.card) (b : ℝ)
    (h : ∀ x : ℝ, x < b → (high w s x).card = (high w t x).card) :
    (∑ i ∈ s, min (w i) b) = ∑ i ∈ t, min (w i) b := by
  have hc (x : ℝ) :
      (high (fun i => min (w i) b) s x).card =
      (high (fun i => min (w i) b) t x).card := by
    by_cases hxb : x < b
    · simpa [high, lt_min_iff, hxb] using h x hxb
    simp [high, lt_min_iff, hxb]
  exact le_antisymm (weighted_le _ s t card fun x => (hc x).le)
    (weighted_le _ t s card.symm fun x => (hc x).ge)

theorem cutoff (s : Finset ι) (b : ℝ) :
    (∑ i ∈ s, w i) = (∑ i ∈ s, min (w i) b) + up (fun i => w i-b) s := by
  unfold up
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases le_total (w i) b with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  exact (add_sub_cancel _ _).symm

theorem pivot_sum (s d t : Finset ι) (card : s.card = t.card) (b : ℝ)
    (low : ∀ x : ℝ, x < b → (high w s x).card = (high w t x).card)
    (hi : ∀ x : ℝ, b ≤ x → (high w s x).card = (high w d x).card) :
    (∑ i ∈ s, w i) = (∑ i ∈ t, w i) +
      (up (fun i => w i-b) d - up (fun i => w i-b) t) := by
  have hu := up_eq (fun i => w i-b) s d (by
    intro x hx
    rw [high_shift, high_shift]
    exact hi _ (le_add_of_nonneg_left hx))
  rw [cutoff w s b, cutoff w t b, clip_eq w s t card b low, hu]
  linarith

end V88.Readings
