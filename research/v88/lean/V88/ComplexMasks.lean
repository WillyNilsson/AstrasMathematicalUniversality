import V88.Masks
import Mathlib.Analysis.Complex.Basic

/-! Common integer masks for simultaneous complex tests at all embeddings. -/

open Real Finset
open Fintype (card)

noncomputable section

namespace V88.Signs

variable {I J : Type} [Fintype I] [Fintype J]

def energy (x : I → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

def value (r : I → ℤ) (x : I → ℂ) : ℂ := ∑ i, (r i : ℂ) * x i

theorem energy_parts (x : I → ℂ) :
    energy x = len (fun i => (x i).re) ^ 2 + len (fun i => (x i).im) ^ 2 := by
  rw [energy, len_sq, len_sq, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

theorem value_parts (r : I → ℤ) (x : I → ℂ) :
    ‖value r x‖ ^ 2 = read r (fun i => (x i).re) ^ 2 + read r (fun i => (x i).im) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [value, Complex.re_sum, Complex.im_sum, read, sq]

def Code (u : I → Bool) (L : ℕ) (D : Fin (L+1) → I → ℤ) : Prop :=
  (∀ i, bit (u i) = ∑ r, 2 ^ r.val * D r i) ∧
  ∀ r i, D r i = -1 ∨ D r i = 0 ∨ D r i = 1

/-- All complex vectors share the same mask and residual at each digit. -/
theorem complex_masks (x : J → I → ℂ) {a : ℝ} (pos : 0 < a)
    (many : 4 * card J ≤ exp (a ^ 2 / 2)) (u : I → Bool) (L : ℕ)
    (width : √(card I) ≤ (2:ℝ)^L) :
    ∃ D, Code u L D ∧
      ∀ r j, ‖value (D r) (x j)‖ ^ 2 ≤ (1+a)^2 * energy (x j) := by
  let tests (p : J × Bool) (i : I) := if p.2 then (x p.1 i).re else (x p.1 i).im
  have count : 2 * card (J × Bool) ≤ exp (a^2 / 2) := by
    rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  obtain ⟨D, reco, letters, good⟩ := masks tests pos count u L width
  refine ⟨D, ⟨reco, letters⟩, fun r j => ?_⟩
  have bd (b : Bool) : read (D r) (tests (j,b)) ^ 2 ≤ (1+a)^2 * len (tests (j,b)) ^ 2 := by
    have le := pow_le_pow_left₀ (abs_nonneg _) (good r (j,b)) 2
    rwa [sq_abs, mul_pow] at le
  rw [value_parts, energy_parts, mul_add]
  exact add_le_add (bd true) (bd false)

end V88.Signs
