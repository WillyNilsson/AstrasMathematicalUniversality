import V88.ReadWitness

/-! The two finite relations coincide up to a change in the bit
budget. The reverse implication already uses scalar outputs. -/
namespace V88.ReadRank
open Finset
noncomputable section

variable {X : Type} [Fintype X]

def tests (U D : X → ℤ) (m K : ℕ) :=
  ∀ (R C : Type) [Fintype R] [Fintype C] (L : R → C → X → ℤ),
    (∀ i, magnitude L i ≤ m) → rank L D ≤ K*rank L U

def scalar (h : X → ℤ) (_ _ : Unit) := h

theorem scalar_zero (h u : X → ℤ) (z : h ⬝ᵥ u = 0) : rank (scalar h) u = 0 := by
  have eq : liftQ (eval (scalar h) u) = 0 := by ext; simp [liftQ,eval,scalar,z]
  rw [rank,eq,Matrix.rank_zero]

theorem scalar_one (h u : X → ℤ) (z : h ⬝ᵥ u ≠ 0) : rank (scalar h) u = 1 := by
  unfold rank
  have p : (liftQ (eval (scalar h) u)).det ≠ 0 := by
    rw [Matrix.det_unique]
    simpa [eval,liftQ,scalar] using z
  simpa using Matrix.rank_of_det_ne_zero p

theorem necessary {U D : X → ℤ} {m K : ℕ} (test : tests U D m K) :
    transfers U D m := by
  intro h size kill
  by_contra read
  have e := test Unit Unit (scalar h) (by simpa [magnitude,scalar])
  rw [scalar_zero _ _ kill,scalar_one _ _ read] at e
  omega

theorem sufficient (U D : X → ℤ) {n J : ℕ} (p : 0 < n)
    (seen : transfers U D (2^(n+n))) (hu : ∀ i, |U i| ≤ 2^(n*J)) :
    tests U D (2^n) (J+4) := by
  intro R C _ _ L h
  exact uniform U D L p seen (by simpa using h) hu

end
end V88.ReadRank
