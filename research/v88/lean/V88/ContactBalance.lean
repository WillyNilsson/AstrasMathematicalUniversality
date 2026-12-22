import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! L n is the logarithm of the shortest length after normalization.
Small consecutive vectors must lie on the same global line. A lower
bound which can depend on that line suffices for recurrence. -/
namespace V88.Contact

theorem coherent {ι : Type} (P : ℕ → ι) (N : ℕ)
    (h : ∀ n ≥ N, P n = P (n+1)) :
    ∀ n ≥ N, P n = P N := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n le ih => exact (h n le).symm.trans ih

theorem balanced {ι : Type} (P : ℕ → ι) (L : ℕ → ℝ)
    (C : ℝ) (sep : ∀ n, P n ≠ P (n+1) → C ≤ L n + L (n+1))
    (fixed : ∀ p : ι, ∃ c : ℝ, ∀ n, P n = p → c ≤ L n) :
    ∃ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B ≤ L n := by
  by_contra! h
  obtain ⟨N,hN⟩ := h (C/2)
  have e (n : ℕ) (hn : N ≤ n) : P n = P (n+1) := by
    by_contra ne
    linarith [sep n ne,hN n hn,hN (n+1) (by omega)]
  obtain ⟨c,hc⟩ := fixed (P N)
  obtain ⟨M,hM⟩ := h c
  have he := coherent P N e (max N M) (le_max_left _ _)
  exact (hM (max N M) (le_max_right _ _)).not_ge (hc _ he)

theorem from_local {ι : Type} (P : ℕ → ι) (L : ℕ → ℝ)
    (effective : ℕ → ℝ) (C : ℝ)
    (det : ∀ n, P n ≠ P (n+1) →
      effective n ≤ (L n+n)+(L (n+1)+(n+1:ℕ))+C)
    (volume : ∀ n : ℕ, 2*n-C ≤ effective n)
    (m : ι → ℝ) (cap : ∀ p, m p ≤ 1)
    (line : ∀ p, ∃ D : ℝ, ∀ n, P n = p →
      effective n - m p*n - D ≤ L n+n) :
    ∃ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B ≤ L n := by
  apply balanced P L (-2*C-1)
  · intro n ne
    have e := det n ne
    rw [Nat.cast_add,Nat.cast_one] at e
    linarith [volume n]
  intro p
  obtain ⟨D,hD⟩ := line p
  refine ⟨-C-D,fun n h => ?_⟩
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  linarith [volume n,hD n h,mul_le_mul_of_nonneg_right (cap p) hn]

end V88.Contact
