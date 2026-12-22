import V88.PortFlux
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! No margin is needed at the distinguished infinite place. The other
places together can cover at most the small norm of the boundary. -/

namespace V88.Ports

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- A lower bound at one place from a nonnegative weighted sum. -/
theorem one_place (n d : V → ℝ) (i : V) (b : ℝ)
    (weights : ∑ v, n v = 1) (nn : ∀ v, 0 ≤ n v)
    (cap : ∀ v, d v ≤ b) (prod : 0 ≤ ∑ v, n v * d v) :
    n i * (b - d i) ≤ b := by
  have line (v : V) := mul_nonneg (nn v) (sub_nonneg.mpr (cap v))
  have hs := single_le_sum (f := fun v => n v * (b - d v))
    (fun v _ => line v) (mem_univ i)
  simp_rw [mul_sub] at hs
  rw [sum_sub_distrib, ← sum_mul, weights, one_mul] at hs
  linarith

/-- Finite-size squeeze. Here B is the log Hilbert norm of the boundary
per tile, multiplied by the rate. Both uses of that norm combine to give
B divided by the place weight. -/
theorem squeeze (n d : V → ℝ) (i : V) (b old w p extra e : ℝ)
    (weights : ∑ v, n v = 1) (nn : ∀ v, 0 ≤ n v) (pos : 0 < n i)
    (cap : ∀ v, d v ≤ b) (prod : 0 ≤ ∑ v, n v * d v)
    (step : old + w + d i ≤ p - extra + b + e) :
    old + (w + extra) ≤ p + b / n i + e := by
  have h := (le_div_iff₀' pos).mpr (one_place n d i b weights nn cap prod)
  linarith

/-- Quantifiers for first shrinking the decomposition error at fixed grid
and then the boundary per tile. The per-place slopes can depend on both. -/
theorem mixed_bound (n : V → ℝ) (i : V) (old w p extra : ℝ)
    (weights : ∑ v, n v = 1) (nn : ∀ v, 0 ≤ n v) (pos : 0 < n i)
    (tests : ∀ u : ℝ, 0 < u → ∃ b : ℝ, b ≤ u ∧
      ∀ e : ℝ, 0 < e → ∃ d : V → ℝ, (∀ v, d v ≤ b) ∧ (0 ≤ ∑ v, n v * d v) ∧
        old + w + d i ≤ p - extra + b + e) :
    old + (w + extra) ≤ p := by
  by_contra! h
  let a := (old + (w + extra) - p) / 3
  have ha : 0 < a := by unfold a; linarith
  obtain ⟨b,hb,rest⟩ := tests (a*n i) (mul_pos ha pos)
  obtain ⟨d,hc,hp,he⟩ := rest a ha
  have hs := squeeze n d i b old w p extra a weights nn pos hc hp he
  have hl := (div_le_iff₀ pos).mpr hb
  unfold a at hs hl
  linarith

end V88.Ports
