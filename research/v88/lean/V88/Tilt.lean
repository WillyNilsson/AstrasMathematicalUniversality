import V88.Collect
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The four ordinary cost laws needed on powers of a fixed alphabet. They hold
for a normalized spectral point via ordinary sums and ordered products.
No positivity hypothesis on coefficients and no arithmetic estimate enter here.
-/

open Finset Real
open scoped Classical

noncomputable section

namespace V88.Retain

structure Costs (I : Type) where
  r : (I → ℤ) → ℝ
  onPow : ∀ n : ℕ, ((Fin n → I) → ℤ) → ℝ
  nn : ∀ X, 0 ≤ r X
  zero : ∀ n, onPow n 0 = 0
  add : ∀ n A B, onPow n (A+B) ≤ onPow n A + onPow n B
  scalar : ∀ n (j : ℤ) A, onPow n (j • A) ≤ onPow n A
  ordered : ∀ n X B (s : Finset (Fin n)), onPow n (word X B s) ≤
    (r B)^s.card * (r X)^(n-s.card)

variable {I : Type} (P : Costs I) {n : ℕ}

theorem finite_sum {J : Type} (s : Finset J) (V : J → (Fin n → I) → ℤ) :
    P.onPow n (∑ j ∈ s, V j) ≤ ∑ j ∈ s, P.onPow n (V j) := by
  induction s using Finset.induction_on with
  | empty => simp [P.zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (P.add _ _ _).trans (add_le_add le_rfl ih)

def above (n : ℕ) (t : ℝ) : Finset (Finset (Fin n)) :=
  univ.powerset.filter fun s => ⌊t * (n:ℝ)⌋₊ < s.card

theorem up (n : ℕ) (t : ℝ) (s) (hs : s ∈ above n t) (u) (h : s ⊆ u) : u ∈ above n t :=
  mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
    lt_of_lt_of_le (mem_filter.mp hs).2 (card_le_card h)⟩

theorem tilt (X B : I → ℤ) (n : ℕ) (t z : ℝ) (hz : 1 < z) :
    P.onPow n (kept X B (above n t)) ≤ ((P.r X + z*P.r B) / z^t)^n := by
  have hp : 0 < z := by linarith
  have hw : 0 < z^t := Real.rpow_pos_of_pos hp _
  rw [div_pow, le_div_iff₀ (pow_pos hw _), regroup X B _ (up n t)]
  have step (s : Finset (Fin n)) (hs : s ∈ above n t) :
      P.onPow n ((∑ u ∈ above n t, coef u s) • word X B s) * (z^t)^n ≤
        (z * P.r B)^s.card * (P.r X)^(n-s.card) := by
    have hcard : t*(n:ℝ) < (s.card:ℝ) := Nat.lt_of_floor_lt (mem_filter.mp hs).2
    have hz' : (z^t)^n ≤ z^s.card := by
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast z s.card]
      exact Real.rpow_le_rpow_of_exponent_le hz.le hcard.le
    refine le_trans (mul_le_mul_of_nonneg_right
      ((P.scalar _ _ _).trans (P.ordered n X B s)) (pow_nonneg hw.le n)) ?_
    have hnn := mul_nonneg (pow_nonneg (P.nn B) s.card) (pow_nonneg (P.nn X) (n-s.card))
    refine (mul_le_mul_of_nonneg_left hz' hnn).trans ?_
    rw [mul_pow]
    exact le_of_eq (by ring)
  refine (mul_le_mul_of_nonneg_right (finite_sum P _ _) (pow_nonneg hw.le _)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum step).trans ?_
  have hnn (s : Finset (Fin n)) :
      0 ≤ (z * P.r B)^s.card * (P.r X)^(n-s.card) :=
    mul_nonneg (pow_nonneg (mul_nonneg hp.le (P.nn B)) _) (pow_nonneg (P.nn X) _)
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun s _ _ => hnn s)).trans ?_
  have h := Finset.prod_add (fun _ : Fin n => z * P.r B)
    (fun _ => P.r X) univ
  simp only [prod_const, card_univ, Fintype.card_fin,
    card_sdiff_of_subset (subset_univ _)] at h
  rw [add_comm]
  exact h.ge

end V88.Retain
