import V88.Format

/-! All-ones outputs and contraction of a full format down to one factor. -/

open Tensor TensorClass Partitions
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

noncomputable section

namespace V88.Format

variable {X Y S A : Type} [ValuedSeminormedRing A] (F : Functional A S)

private theorem free_sum {ι : Type} (a : ι → TensorClass A S)
    (h : ∀ i, F (a i) ≤ 1) (s : Finset ι) : F (∑ i ∈ s, a i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Functional.apply_add]
    exact (mul_le_of_le_one_left (F.nonneg _) (h i)).trans ih

variable [Fintype X] [Fintype Y]

/-- Gluing on a nonempty layout lets us create the all-ones output for free. -/
theorem ones (L : Layout S X) : size F L (1 : X → A) ≤ 1 := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h =>
    rw [show (1 : X → A) = 0 from Subsingleton.elim _ _, zero_size]
    exact zero_le_one
  | inr h =>
    let := L.finite_supp.fintype
    let B (i : L.supp) := L.Leg i
    let (i : L.supp) : Fintype (B i) :=
      Fintype.ofSurjective (L.coord i) (L.coord_surjective i)
    let κ (i : L.supp) := Partitions.single (B i) i.val
    let μ (i : L.supp) := (1 : B i → A)
    have one (i : L.supp) : F (classOf (κ i) (μ i)) ≤ 1 :=
      F.le_one_of_rel
        (single_isAsympRestriction_scalar_one (κ := (⊥ : Partitions Unit (B i)))
          (by simp [μ]) i.val)
    have le := free_sum F _ one Finset.univ
    rw [← classOf_pi] at le
    rw [size_eq]
    refine le_trans (F.isAsympMonotone.monotone (IsSimulatedBy.classOf_le ?_)) le
    refine IsSimulatedBy.of_equiv (L.legEquivOn L.supp Set.Subset.rfl)
      (by simp [μ]) fun s x y hxy => ?_
    by_cases hs : s ∈ L.supp
    · exact (L.coord_eq_iff s x y).mp
        (Partitions.push_apply.1 (hxy ⟨s,hs⟩) () rfl)
    exact L.rel_of_notMem hs x y

theorem contract (L : Layout S X) (M : Layout S Y) (T : X × Y → A) (U : Y → A)
    (h : ∀ y, U y = ∑ x, T (x,y)) : size F M U ≤ size F (L.prod M) T := by
  classical
  rw [size_eq, size_eq]
  refine F.isAsympMonotone.monotone (IsSimulatedBy.classOf_le
    (IsSimulatedBy.of_sum_fiber Prod.snd ?_ fun _ _ _ _ _ rel => rel.2))
  intro y
  rw [h, Finset.sum_filter, Fintype.sum_prod_type]
  simp

end V88.Format
