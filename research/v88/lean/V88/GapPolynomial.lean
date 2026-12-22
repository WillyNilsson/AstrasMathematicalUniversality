import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic

/-! A Jacobi recurrence has no adjacent zeros. Three adjacent
coordinates at an interior index distinguish distinct eigenvalues. -/
namespace V88.Paired
noncomputable section

def recurrence (A B C : ℕ → ℝ) (s : ℝ) (u : ℕ → ℝ) :=
  ∀ j, A (j+1)*u (j+2) + (B (j+1)-s)*u (j+1) + C (j+1)*u j = 0

variable (A B C : ℕ → ℝ) {s : ℝ} {u : ℕ → ℝ}

theorem adjacent (rec : recurrence A B C s u) (first : u 0 ≠ 0) (k : ℕ)
    (pos : ∀ i, i < k → C (i+1) ≠ 0) :
    u k ≠ 0 ∨ u (k+1) ≠ 0 := by
  induction k with
  | zero => exact Or.inl first
  | succ k ih =>
    by_contra! h
    obtain ⟨hl,hr⟩ := h
    have e := rec k
    rw [hl,hr,mul_zero,mul_zero,zero_add,zero_add] at e
    have ht := (mul_eq_zero.mp e).resolve_left (pos k (by omega))
    exact (ih (fun _ hi => pos _ (by omega))).elim (fun h => h ht) (fun h => h hl)

theorem independent_window {v : ℕ → ℝ} (rec : recurrence A B C s u)
    (base : recurrence A B C 0 v) (j : ℕ) (nz : v (j+1) ≠ 0)
    (fst : u 0 ≠ 0) (hs : s ≠ 0) (pos : ∀ i, i < j → C (i+1) ≠ 0) :
    v (j+1)*u j - v j*u (j+1) ≠ 0 ∨
    v (j+1)*u (j+2) - v (j+2)*u (j+1) ≠ 0 := by
  by_contra! q
  obtain ⟨hl,hr⟩ := q
  have he : s * v (j+1) * u (j+1) = 0 := by
    linear_combination u (j+1) * base j - v (j+1) * rec j + A (j+1)*hr + C (j+1)*hl
  have h := (mul_eq_zero.mp he).resolve_left (mul_ne_zero hs nz)
  rw [h,mul_zero,sub_zero] at hl
  have ht := (mul_eq_zero.mp hl).resolve_left nz
  exact (adjacent A B C rec fst j pos).elim (fun g => g ht) (fun g => g h)

end
end V88.Paired
