import V88.Optimal

/-! Raise the pivot strictly above all columns. The resulting greedy
basis is optimal subject to retaining the pivot, at every threshold. -/

noncomputable section
namespace V88.Readings

open Finset Submodule
open scoped Classical

variable {ι : Type} (w : ι → ℝ) (i : ι) (m : ℝ)

def raised (j : ι) : ℝ := if j = i then m else w j

theorem below {x : ℝ} (h : x < w i) (hm : w i < m) (a : Finset ι) :
    high (raised w i m) a x = high w a x := by
  ext j
  simp only [high, mem_filter]
  by_cases e : j = i
  · subst j
    simp [raised, h, h.trans hm]
  simp [raised, e]

theorem above {x : ℝ} (hx : w i ≤ x) (hxm : x < m) {a : Finset ι} (hi : i ∈ a) :
    (high (raised w i m) a x).card = (high w a x).card + 1 := by
  have he : high (raised w i m) a x = insert i (high w a x) := by
    ext j
    simp only [high, mem_insert, mem_filter]
    by_cases h : j = i
    · subst j
      simp [raised, hi, hxm]
    simp [raised, h]
  rw [he, card_insert_of_notMem]
  simp [high, not_lt.mpr hx]

variable {V : Type} (K : Type) [Field K] [AddCommGroup V] [Module K V]
  (v : ι → V) {s b : Finset ι}

theorem contains (hi : i ∈ s) (ne : v i ≠ 0) (hm : ∀ j ∈ s, w j < m)
    (h : best K v (raised w i m) s b) : i ∈ b := by
  by_contra hb
  have hef : (b.filter fun j => raised w i m i ≤ raised w i m j) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨hjb,hj⟩ := mem_filter.mp hj
    have e : j ≠ i := by rintro rfl; exact hb hjb
    have hx : m ≤ w j := by simpa [raised, e] using hj
    exact (hm j (h.1 hjb)).not_ge hx
  have hvi := h.2.2 i hi
  rw [hef] at hvi
  exact ne (by simpa [columns] using hvi)

variable [FiniteDimensional K V]

theorem pinned (hi : i ∈ s) (ne : v i ≠ 0) (hm : ∀ j ∈ s, w j < m)
    (h : best K v (raised w i m) s b) {a : Finset ι}
    (ha : eligible K v s a) (hai : i ∈ a) (x : ℝ) :
    (high w a x).card ≤ (high w b x).card := by
  have hc := dominates K v _ h ha x
  rcases lt_or_ge x (w i) with hu|hu
  · rwa [below w i m hu (hm i hi), below w i m hu (hm i hi)] at hc
  rcases lt_or_ge x m with hx|hx
  · have hbi := contains w i m K v hi ne hm h
    rw [above w i m hu hx hai, above w i m hu hx hbi] at hc
    exact Nat.le_of_succ_le_succ hc
  have he : high w a x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨hja,hxj⟩ := mem_filter.mp hj
    exact (hm j (ha.1 hja)).not_ge (hx.trans hxj.le)
  simp [he]

end V88.Readings
