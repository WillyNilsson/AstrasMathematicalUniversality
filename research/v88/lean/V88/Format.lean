import V88.Visible
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

/-!
Directly evaluate an OpenAI layout by an AAC functional over its original
coefficient ring. The finite format can be empty, and a site can be unused.
-/

open Tensor TensorClass Partitions
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

noncomputable section

namespace V88.Format

variable {X Y S A : Type} [ValuedSeminormedRing A]

@[instance_reducible] def part (L : Layout S X) : Partitions S X := L.setoid

instance finitePart [Finite X] (L : Layout S X) : (part L).HasFiniteSupport where
  eventually_rel := by
    change {s | ∀ x y, part L s x y}ᶜ.Finite
    refine L.finite_supp.subset ?_
    intro s hs
    by_contra h
    exact hs (fun x y => L.rel_of_notMem h x y)

variable (F : Functional A S)

/-- The non-logarithmic value before extending coefficients to a field. -/
def size [Finite X] (L : Layout S X) (T : X → A) : ℝ :=
  letI := Fintype.ofFinite X
  F (classOf (part L) T)

theorem size_eq [f : Fintype X] (L : Layout S X) (T : X → A) :
    size F L T = F (classOf (part L) T) := by
  unfold size
  have eq : Fintype.ofFinite X = f := Subsingleton.elim _ _
  rw [eq]

variable [Fintype X] [Fintype Y]

theorem nonneg (L : Layout S X) (T : X → A) : 0 ≤ size F L T := by
  rw [size_eq]
  exact F.nonneg _

theorem tmul_size (L : Layout S X) (M : Layout S Y) (T : X → A) (U : Y → A) :
    size F (L.prod M) (tmul T U) = size F L T * size F M U := by
  rw [size_eq, size_eq, size_eq, ← Functional.apply_add]
  rfl

theorem smul_size (L : Layout S X) (c : A) (T : X → A) :
    size F L (c • T) = (abv A c : ℝ) * size F L T := by
  rw [size_eq, size_eq, classOf_smul, Functional.apply_add, Value.scalar_eq]

theorem zero_size (L : Layout S X) : size F L (0 : X → A) = 0 := by
  simpa using smul_size F L 0 0

theorem entry (L : Layout S X) (T : X → A) (x : X) :
    (abv A (T x) : ℝ) ≤ size F L T := by
  classical
  rw [size_eq, ← Value.scalar_eq F]
  apply F.isAsympMonotone.monotone
  apply IsSimulatedBy.classOf_le
  refine IsSimulatedBy.of_injective (h := fun _ : Unit => x)
    (Function.injective_of_subsingleton _) (fun _ _ => rfl) ?_ (by simp)
  intro z _ near
  refine ⟨(), (L.separate ?_).symm⟩
  intro s
  obtain ⟨_, ⟨i, _, rfl⟩, eq⟩ := near s
  exact eq

end V88.Format
