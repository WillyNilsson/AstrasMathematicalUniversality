import V88.ReadForms

/-! Any integer matrix of linear forms, with one common bound on
the coefficient mass of each row. -/
namespace V88.ReadRank
open Finset Matrix
noncomputable section

variable {X R C : Type} [Fintype X] [Fintype C] [Fintype R]

def transfers (U D : X → ℤ) (m : ℕ) :=
  ∀ h : X → ℤ, ∑ i, |h i| ≤ (m:ℤ) → h ⬝ᵥ U = 0 → h ⬝ᵥ D = 0

def rank (L : R → C → X → ℤ) (u : X → ℤ) := (liftQ (eval L u)).rank

theorem finite (U D : X → ℤ) (L : R → C → X → ℤ) {B b H : ℕ}
    (seen : transfers U D (B*b)) (size : ∀ i, magnitude L i ≤ B)
    (hu : ∀ i, |U i| ≤ H) :
    (b+1)^rank L D ≤ (2*(B*b*H)+1)^rank L U := by
  refine count (eval L U) (eval L D) _ _ ?_ ?_
  · intro T _ e inj a small kill i
    rw [evaluate]
    apply seen
    · rw [Nat.cast_mul]
      exact (control L inj a small i).trans
        (mul_le_mul_of_nonneg_right (size i) (by positivity))
    · rw [← evaluate]
      exact kill i
  · intro T _ e inj a small i
    rw [evaluate,Nat.cast_mul,Nat.cast_mul]
    exact (value U hu _).trans (mul_le_mul_of_nonneg_right
      ((control L inj a small i).trans
        (mul_le_mul_of_nonneg_right (size i) (by positivity))) (by positivity))

omit [Fintype R] [Fintype C] in
theorem from_entries (U D : X → ℤ) (m : ℕ)
    (see : ∀ h : X → ℤ, (∀ i, |h i| ≤ m) → h ⬝ᵥ U = 0 → h ⬝ᵥ D = 0) :
    transfers U D m := by
  intro h small
  exact see h fun i => (single_le_sum (f := fun i => |h i|)
    (fun _ _ => abs_nonneg _) (mem_univ i)).trans small

end
end V88.ReadRank
