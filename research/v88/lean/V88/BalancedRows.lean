import V88.RowIdeal
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Four additional blocks equalize the Euclidean norms at infinity
and preserve the row module at every finite place. -/

namespace V88.Records

open Submodule Finset

theorem coefficients {D : ℕ} (h : 0 < D) :
    ∃ c : Fin 5 → ℕ, c 0 = 1 ∧ ∑ i, c i ^ 2 = D^2 := by
  obtain ⟨a,b,c,d,e⟩ := Nat.sum_four_squares (D^2-1)
  refine ⟨![1,a,b,c,d], rfl, ?_⟩
  have he : a^2+b^2+c^2+d^2+1=D^2 := by
    rw [e, Nat.sub_add_cancel (show 0 < D^2 by positivity)]
  simp [Fin.sum_univ_succ]
  omega

theorem euclidean {D : ℕ} {c : Fin 5 → ℕ} (hc : ∑ i, c i ^ 2 = D^2)
    (x : ℝ) : ∑ i, ((c i : ℝ)*x)^2 = ((D:ℝ)*x)^2 := by
  simp_rw [mul_pow]
  rw [← sum_mul]
  have h : ∑ i, (c i : ℝ)^2 = (D:ℝ)^2 := by exact_mod_cast hc
  rw [h]

variable {V J : Type} (R : Type) [CommRing R] [AddCommGroup V] [Module R V]
  (B : J → V)

theorem primitive_rows {c : Fin 5 → ℕ} (hc : c 0 = 1) :
    span R (Set.range (fun p : Fin 5 × J => (c p.1 : R) • B p.2)) = span R (Set.range B) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact (span R (Set.range B)).smul_mem _ (subset_span (Set.mem_range_self _))
  apply span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨(0,j),by simp [hc]⟩

theorem smaller_rows (S : Submodule R V) {D : ℕ} (h : ∀ j, (D:R) • B j ∈ S) :
    S ⊔ span R (Set.range (fun j => (D:R) • B j)) = S := by
  apply sup_eq_left.mpr
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact h j

end V88.Records
