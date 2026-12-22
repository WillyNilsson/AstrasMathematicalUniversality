import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! A four-point reduction for functions of a finite planar set. -/

open Finset
open scoped Classical Pointwise

noncomputable section

namespace V88.Radial

variable {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

theorem split [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = 2)
    (s : Finset E) (large : 4 ≤ #s) :
    ∃ a : Finset E, a ⊆ s ∧ #a ≤ 2 ∧
      (convexHull ℝ (a : Set E) ∩ convexHull ℝ (↑(s \ a) : Set E)).Nonempty := by
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq large
  let f : t → E := Subtype.val
  have dep : ¬ AffineIndependent ℝ f := by
    refine (finrank_vectorSpan_le_iff_not_affineIndependent ℝ f
      (n := 2) (by simpa using ht)).mp ?_
    exact (Submodule.finrank_le _).trans dim.le
  obtain ⟨I, z, hz, hz'⟩ := Convex.radon_partition dep
  have tc : Fintype.card ↥t = 4 := by simpa using ht
  have small : ∃ J : Set ↥t, #J.toFinset ≤ 2 ∧
      z ∈ convexHull ℝ (f '' J) ∧ z ∈ convexHull ℝ (f '' Jᶜ) := by
    by_cases h : #I.toFinset ≤ 2
    · exact ⟨I,h,hz,hz'⟩
    refine ⟨Iᶜ, ?_, hz', by simpa using hz⟩
    rw [Set.toFinset_compl, card_compl, tc]
    omega
  obtain ⟨J,hJ,hz₁,hz₂⟩ := small
  refine ⟨J.toFinset.image f, ?_, card_image_le.trans hJ, z, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hts i.property
  · simpa only [coe_image, Set.coe_toFinset] using hz₁
  refine convexHull_mono ?_ hz₂
  rintro _ ⟨i,hi,rfl⟩
  refine mem_sdiff.mpr ⟨hts i.property, fun h => ?_⟩
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  have ej : j = i := Subtype.ext e
  subst j
  exact hi (Set.mem_toFinset.mp hj)

/-- The extra equation also allows a=b, for a redundant point. -/
theorem reduce [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = 2)
    (w : Finset E → ℝ)
    (triangle : ∀ a b c, w {a,b,c} = 0)
    (square : ∀ (u : Finset E) (a b z : E), z ∈ segment ℝ a b →
      z ∈ convexHull ℝ (u : Set E) →
      w (insert a (insert b u)) + w u = w (insert a u) + w (insert b u))
    (s : Finset E) (hs : s.Nonempty) : w s = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hp : 0 < #s := card_pos.mpr hs
    by_cases large : 4 ≤ #s
    · obtain ⟨t,ht,ht2,z,hz,hz'⟩ := split dim s large
      let u := s \ t
      have hu : u.Nonempty := by
        rw [← card_pos, show u = s \ t from rfl, card_sdiff_of_subset ht]
        omega
      have hn : 0 < #t := card_pos.mpr (by
        rw [← coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
        exact ⟨z,hz⟩)
      have hs' : t ∪ u = s := union_sdiff_of_subset ht
      have lt : #u + #t = #s := by
        rw [show u = s \ t from rfl, card_sdiff_of_subset ht]
        exact Nat.sub_add_cancel (card_le_card ht)
      have wu := ih u (⟨sdiff_subset, fun e => (Nat.not_lt.mpr (card_le_card e)) (by omega)⟩) hu
      change z ∈ convexHull ℝ (u : Set E) at hz'
      by_cases h1 : #t = 1
      · obtain ⟨a,ha⟩ := card_eq_one.mp h1
        rw [ha,singleton_union] at hs'
        have e := square u a a z (by simpa [← convexHull_pair,ha] using hz) hz'
        rw [insert_idem,hs'] at e
        linarith
      obtain ⟨a,b,hab,h2⟩ := card_eq_two.mp (show #t = 2 by omega)
      rw [h2,insert_union,singleton_union] at hs'
      have e := square u a b z (by simpa [← convexHull_pair,h2] using hz) hz'
      have step (x : E) (hx : x ∈ t) : w (insert x u) = 0 := by
        refine ih _ ?_ (insert_nonempty ..)
        have inc : insert x u ⊆ s := insert_subset (ht hx) sdiff_subset
        exact ⟨inc, fun e => (Nat.not_lt.mpr (card_le_card e)) (by
          have := card_insert_le x u
          omega)⟩
      rw [hs',wu,step a (by simp [h2]),step b (by simp [h2])] at e
      linarith
    have low : #s = 1 ∨ #s = 2 ∨ #s = 3 := by omega
    rcases low with one|two|three
    · obtain ⟨a,rfl⟩ := card_eq_one.mp one
      simpa using triangle a a a
    · obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp two
      simpa using triangle a b b
    obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp three
    exact triangle a b c

end V88.Radial
