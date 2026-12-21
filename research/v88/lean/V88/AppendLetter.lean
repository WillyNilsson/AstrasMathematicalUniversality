import V88.DualBlocks
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic

/-! A coordinate-free induction for the vertical quotient spaces.
An extra letter outside a given coordinate detects every relation vector. -/

noncomputable section

open LinearMap Module

namespace V88.Dual

variable {V U W : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup W] [Module ℚ W]

def relation (c : V → U →ₗ[ℚ] W) : U →ₗ[ℚ] (V → W) := LinearMap.pi c

abbrev NewSpace (c : V → U →ₗ[ℚ] W) := (V → W) ⧸ LinearMap.range (relation c)

theorem relation_injective [Nonempty V] (c : V → U →ₗ[ℚ] W)
    (hc : ∀ i, Function.Injective (c i)) : Function.Injective (relation c) := by
  intro x y he
  obtain ⟨i⟩ := ‹Nonempty V›
  exact hc i (congrFun he i)

variable [DecidableEq V]

def letter (c : V → U →ₗ[ℚ] W) (i : V) : W →ₗ[ℚ] NewSpace c :=
  (LinearMap.range (relation c)).mkQ.comp (LinearMap.single ℚ (fun _ => W) i)

theorem letter_injective [Nontrivial V] (c : V → U →ₗ[ℚ] W)
    (hc : ∀ i, Function.Injective (c i)) (i : V) :
    Function.Injective (letter c i) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  change (LinearMap.range (relation c)).mkQ (Pi.single i x) = 0 at hx
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨y,hy⟩ := hx
  obtain ⟨j,hj⟩ := exists_ne i
  have he : c j y = 0 := by simpa [relation, hj] using congrFun hy j
  have hy0 : y = 0 := hc j (he.trans (map_zero _).symm)
  rw [hy0, map_zero] at hy
  simpa using congrFun hy.symm i

omit [DecidableEq V] in
theorem dims [Fintype V] [Nonempty V] [FiniteDimensional ℚ U] [FiniteDimensional ℚ W]
    (c : V → U →ₗ[ℚ] W) (hc : ∀ i, Function.Injective (c i)) :
    finrank ℚ U + finrank ℚ (NewSpace c) = Fintype.card V * finrank ℚ W := by
  have h := (LinearMap.range (relation c)).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj (relation_injective c hc),
    Module.finrank_pi_fintype] at h
  rw [add_comm]
  simpa using h

end V88.Dual
