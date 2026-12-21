import V88.Slope

/-!
For a product of identical slopes up to coordinate swaps, vanishing on all
patterns with fewer than p exceptional slots forces two constraints on the
lowest-degree nonzero coefficient. One constraint is integer divisibility,
the other comes from testing with the complementary slots exceptional.
-/

open Finset

namespace V88.Slope

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem limited (s : Finset ι) (v c : ι → Point) (h : ∀ i ∉ s, v i = c i) :
    changed c v ≤ #s := by
  unfold changed
  calc _ ≤ ∑ i, if i ∈ s then (1 : ℕ) else 0 := by
              refine sum_le_sum fun i _ => ?_
              by_cases hi : i ∈ s
              · simp only [hi, ite_true]
                split <;> simp
              · simp [hi, h i hi]
       _ = _ := by simp

theorem power (f : Form ι) (u v : ι → Point) (m : ℤ) (s : Finset ι) :
    f (s.piecewise (m • u) v) = m ^ #s * f (s.piecewise u v) := by
  have eq : s.piecewise (m • u) v =
      (fun i => (if i ∈ s then m else 1) • (s.piecewise u v i)) := by
    funext i
    by_cases h : i ∈ s <;> simp [h]
  rw [eq, f.map_smul_univ]
  simp only [RingHom.id_apply, smul_eq_mul, prod_ite_mem_eq, prod_const]

theorem coefficient (f : Form ι) (u v : ι → Point) (m : ℤ) (p : ℕ)
    (h : Kills f (m • u + v) p) (t : Finset ι) :
    m ^ (p - #t) ∣ f (t.piecewise u v) := by
  let c := m • u + v
  let w := t.piecewise u c
  have eq : t.piecewise u v = tᶜ.piecewise (m • (-u) + w) w := by
    funext i
    by_cases hi : i ∈ t
    · simp [hi, w]
    · simp [hi, w, c]
  rw [eq, f.map_piecewise_add]
  refine dvd_sum fun s _ => ?_
  by_cases hs : p ≤ #s + #t
  · rw [power]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  · have bd := limited (s ∪ t) (s.piecewise (m • (-u)) w) c (by
      intro i hi
      simp only [mem_union, not_or] at hi
      simp [hi.1, hi.2, w])
    have small : changed c (s.piecewise (m • (-u)) w) < p :=
      lt_of_le_of_lt (bd.trans (card_union_le _ _)) (lt_of_not_ge hs)
    rw [h _ small]
    exact dvd_zero _

theorem degree (f : Form ι) (u v : ι → Point) {m : ℤ} (hm : m ≠ 0) (p : ℕ)
    (h : Kills f (m • u + v) p) (s : Finset ι) (hne : f (s.piecewise u v) ≠ 0)
    (min : ∀ t : Finset ι, t ⊂ s → f (t.piecewise u v) = 0) :
    p + #s ≤ Fintype.card ι := by
  have ne : f (s.piecewise (m • u + v) v) ≠ 0 := by
    rw [f.map_piecewise_add, sum_eq_single_of_mem s (mem_powerset.mpr (Subset.rfl))]
    · rw [power]
      exact mul_ne_zero (pow_ne_zero _ hm) hne
    · intro t ht diff
      rw [power, min t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht, diff⟩),
        mul_zero]
  have bd := limited sᶜ (s.piecewise (m • u + v) v) (m • u + v)
    (by intro i hi; simp at hi; simp [hi])
  have le : p ≤ #sᶜ := le_trans (le_of_not_gt fun lt => ne (h _ lt)) bd
  rw [card_compl] at le
  have := card_le_univ s
  omega

end V88.Slope
