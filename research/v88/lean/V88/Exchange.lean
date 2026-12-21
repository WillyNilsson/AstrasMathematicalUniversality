import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Tools for the endpoint argument. A list of the minimum possible length
spanning an independent family is itself independent and has the same span.
Labels at different basis positions separate entire independent families.
-/

open Finset Submodule
open Fintype (card)
open scoped Classical

noncomputable section

namespace V88.Join

variable {K Z I J X : Type} [Field K] [AddCommGroup Z] [Module K Z]
    [Fintype I] [Fintype J]

theorem exchange (u : I → Z) (v : J → Z) (li : LinearIndependent K u)
    (same : card J ≤ card I) (inside : ∀ i, u i ∈ span K (Set.range v)) :
    LinearIndependent K v ∧ span K (Set.range v) = span K (Set.range u) := by
  let : FiniteDimensional K (span K (Set.range v)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range v)
  have le : span K (Set.range u) ≤ span K (Set.range v) :=
    span_le.mpr (Set.range_subset_iff.mpr inside)
  have size := (linearIndependent_iff_card_eq_finrank_span.mp li)
  have up : Set.finrank K (Set.range v) ≤ Set.finrank K (Set.range u) :=
    (finrank_range_le_card v).trans (same.trans size.le)
  exact ⟨linearIndependent_iff_card_le_finrank_span.mpr
    (same.trans (size.le.trans (Submodule.finrank_mono le))),
    (Submodule.eq_of_le_of_finrank_le le up).symm⟩

omit [Fintype I] in
theorem mem (K : Type) [Field K] [Module K Z] (v : I → Z) (i : I) :
    v i ∈ span K (Set.range v) := subset_span (Set.mem_range_self i)

theorem disjoint (pos : I → X) (inj : Function.Injective pos)
    (z : I → J → Z) (li : ∀ i, LinearIndependent K (z i)) :
    LinearIndependent K (fun a : I × J => (Pi.single (pos a.1) (z a.1 a.2) : X → Z)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc a
  have eq := congrFun hc (pos a.1)
  have one : ∑ j, c (a.1,j) • z a.1 j = 0 := by
    simpa [Fintype.sum_prod_type, Finset.sum_apply, Pi.single_apply, inj.eq_iff] using eq
  exact Fintype.linearIndependent_iff.mp (li a.1) _ one a.2

/-- If an independent family of scalar functions is supported on T, then
the size of T is at least the number of functions. -/
theorem many (f : I → X → K) (li : LinearIndependent K f) (T : Finset X)
    (cover : ∀ i x, f i x ≠ 0 → x ∈ T) : card I ≤ #T := by
  let g (i) (x : T) := f i x
  have h : LinearIndependent K g := by
    apply Fintype.linearIndependent_iff.mpr
    intro c eq
    refine Fintype.linearIndependent_iff.mp li c ?_
    funext x
    by_cases hx : x ∈ T
    · simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, g] using
        congrFun eq ⟨x,hx⟩
    · have h0 (i) : f i x = 0 := by by_contra ne; exact hx (cover i x ne)
      simp [Finset.sum_apply, h0]
  simpa using h.fintype_card_le_finrank

end V88.Join
