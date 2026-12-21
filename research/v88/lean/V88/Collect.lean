import V88.Signs

/-!
For any selection which is closed under supersets, expand the surviving
words a second time and collect all signs for each ordered set of positions.
This is the integral identity used before applying any price bound.
-/

open Finset
open scoped Classical

noncomputable section

namespace V88.Retain

variable {I : Type} {n : ℕ}

def word (X B : I → ℤ) (s : Finset (Fin n)) (x : Fin n → I) : ℤ :=
  (∏ i ∈ s, B (x i)) * ∏ i ∈ univ \ s, X (x i)

def full (n : ℕ) (X : I → ℤ) (x : Fin n → I) : ℤ := ∏ i, X (x i)

def kept (X B : I → ℤ) (K : Finset (Finset (Fin n))) : (Fin n → I) → ℤ :=
  ∑ s ∈ K, word (X - B) B s

def coef (s t : Finset (Fin n)) : ℤ :=
  (∏ i ∈ t, if i ∈ s then (1:ℤ) else -1) *
    ∏ i ∈ univ \ t, if i ∈ s then (0:ℤ) else 1

theorem single (X B : I → ℤ) (s : Finset (Fin n)) :
    word (X - B) B s = ∑ t ∈ univ.powerset, coef s t • word X B t := by
  funext x
  let f (i : Fin n) : ℤ := (if i ∈ s then 1 else -1) * B (x i)
  let g (i : Fin n) : ℤ := (if i ∈ s then 0 else 1) * X (x i)
  have he (i : Fin n) : f i + g i = if i ∈ s then B (x i) else (X - B) (x i) := by
    by_cases h : i ∈ s
    · simp [f, g, h]
    · simp [f, g, h, sub_eq_add_neg, add_comm]
  have hw : (∏ i, (f i + g i)) = word (X - B) B s x := by
    simp_rw [he]
    rw [prod_ite, word]
    congr 2
    · ext i
      simp
    · ext i
      simp
  rw [← hw, prod_add, Finset.sum_apply]
  refine sum_congr rfl fun t _ => ?_
  simp only [f, g, prod_mul_distrib, Pi.smul_apply, smul_eq_mul, coef, word]
  ring

theorem coef_vanish (s t : Finset (Fin n)) (h : ¬ s ⊆ t) : coef s t = 0 := by
  obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp h
  have ht : i ∈ (univ \ t) := by simp [hit]
  unfold coef
  rw [Finset.prod_eq_zero (f := fun j => if j ∈ s then (0:ℤ) else 1) ht (by simp [hi]), mul_zero]

theorem regroup (X B : I → ℤ) (K : Finset (Finset (Fin n)))
    (up : ∀ s ∈ K, ∀ t, s ⊆ t → t ∈ K) :
    kept X B K = ∑ t ∈ K, (∑ s ∈ K, coef s t) • word X B t := by
  unfold kept
  simp_rw [single]
  rw [sum_comm]
  simp_rw [← sum_smul]
  refine (sum_subset (s₁ := K) (s₂ := univ.powerset)
    (fun t _ => mem_powerset.mpr (subset_univ t)) ?_).symm
  intro t _ ht
  have hz : (∑ s ∈ K, coef s t) = 0 :=
    sum_eq_zero fun s hs => coef_vanish s t (fun h => ht (up s hs t h))
  rw [hz, zero_smul]

theorem all (X B : I → ℤ) (n : ℕ) :
    full n X = kept X B (univ : Finset (Fin n)).powerset := by
  funext x
  have eq (i : Fin n) : X (x i) = B (x i) + (X - B) (x i) := by
    simp
  unfold full kept
  simp_rw [eq]
  rw [prod_add, Finset.sum_apply]
  rfl

theorem precision (X B : I → ℤ) (p : ℤ) (j r : ℕ)
    (hXB : ∀ i, p^j ∣ X i - B i) (x : Fin n → I) :
    p^(j*(n-r)) ∣ full n X x -
      kept X B ((univ : Finset (Fin n)).powerset.filter fun s => r < s.card) x := by
  rw [all X B, kept, kept, Finset.sum_apply, Finset.sum_apply,
    ← sum_filter_add_sum_filter_not _ (fun s : Finset (Fin n) => r < s.card), add_sub_cancel_left]
  refine Finset.dvd_sum fun s hs => dvd_mul_of_dvd_right ?_ _
  have small := le_of_not_gt (mem_filter.mp hs).2
  have hcard : (univ \ s).card = n - s.card := by
    rw [card_sdiff_of_subset (subset_univ _)]
    simp
  have hh := prod_dvd_prod_of_dvd (s := univ \ s) (fun _ => p^j)
    (fun i => (X-B) (x i)) (fun i _ => hXB (x i))
  rw [prod_const, hcard, ← pow_mul] at hh
  exact dvd_trans (pow_dvd_pow p (Nat.mul_le_mul_left j (Nat.sub_le_sub_left small n))) hh

end V88.Retain
