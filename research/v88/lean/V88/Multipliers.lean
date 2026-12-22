import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Two implications for the angular argument. The recurrence for the
multipliers is the one in SAC Lemma 7.13 (OpenAI). -/

namespace V88.Profiles

theorem multipliers {s : ℝ} (hn : ∀ n : ℕ, s ≠ n)
    (c : ℕ → ℝ) (hz : 0 < c 0) (ho : 0 < c 1)
    (rec : ∀ n : ℕ, (s+n+2)*c (n+2) = (s-n)*c n) (n : ℕ) :
    c n ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact hz.ne'
    | 1 => exact ho.ne'
    | m+2 =>
      intro e
      have h := rec m
      rw [e, mul_zero] at h
      exact mul_ne_zero (sub_ne_zero.mpr (hn m)) (ih m (by omega)) h.symm

private theorem squeeze {x y C : ℝ} (h : ∀ n : ℕ, 0 < n → (n : ℝ) * x ≤ n * y + C) :
    x ≤ y := by
  by_contra! h'
  obtain ⟨n,hn⟩ := exists_nat_gt (max (C / (x-y)) 0)
  have hn' : 0 < n := by exact_mod_cast (max_lt_iff.mp hn).2
  have he := (div_lt_iff₀ (sub_pos.mpr h')).mp (max_lt_iff.mp hn).1
  linarith [h n hn']

theorem extrusion (F : ℕ → ℝ) (k C : ℝ)
    (bend : ∀ n : ℕ, 0 < n → (n:ℝ)*(F 1-F 0) ≤ F n-F 0)
    (stepBound : ∀ n : ℕ, F (n+1)-F n ≤ F 1-F 0)
    (upper : ∀ n : ℕ, F n ≤ (n:ℝ)*k+C)
    (lower : ∀ n : ℕ, (n:ℝ)*k-C ≤ F n) :
    F 1-F 0 = k := by
  have chain (n : ℕ) : F n-F 0 ≤ (n:ℝ)*(F 1-F 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith [stepBound n]
  apply le_antisymm
  · apply squeeze (C := C-F 0)
    intro n hn
    linarith [bend n hn, upper n]
  apply squeeze (C := C+F 0)
  intro n _
  linarith [lower n, chain n]

end V88.Profiles
