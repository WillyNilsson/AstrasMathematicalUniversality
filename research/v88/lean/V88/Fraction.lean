import V88.Format
import V88.LogHull

/-!
Extending the nonnegative value from a domain to its fraction field.
The valuation is allowed to be nontrivial. No division in the domain.
-/

open Tensor TensorClass Partitions
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

noncomputable section

namespace V88.Format

open scoped nonZeroDivisors

variable {X Y S A K : Type} [ValuedSeminormedRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] (F : Functional A S)
    (α : AbsoluteValue K ℝ) (ha : ∀ a : A, α (algebraMap A K a) = (abv A a : ℝ))

theorem clear (A : Type) [ValuedSeminormedRing A] [IsDomain A]
    [Algebra A K] [IsFractionRing A K] [Finite X] (T : X → K) :
    ∃ (d : A) (U : X → A), algebraMap A K d ≠ 0 ∧
      ∀ x, algebraMap A K (U x) = algebraMap A K d * T x := by
  let := Fintype.ofFinite X
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples A⁰ Finset.univ T
  have pick (x : X) : ∃ a : A, algebraMap A K a = algebraMap A K d * T x := by
    obtain ⟨a, ha⟩ := hd x (Finset.mem_univ _)
    exact ⟨a, by simpa [Algebra.smul_def] using ha⟩
  choose U hU using pick
  exact ⟨d, U, (IsLocalization.map_units K d).ne_zero, hU⟩

variable [Finite X]

include ha in
theorem quote_exists (L : Layout S X) (T : X → K) :
    ∃ r : ℝ, ∀ (c : A) (U : X → A), (∀ x, algebraMap A K (U x) = algebraMap A K c * T x) →
      α (algebraMap A K c) * r = size F L U := by
  let := Fintype.ofFinite X
  obtain ⟨d,B,hd,hB⟩ := clear A T
  have pos := α.pos hd
  refine ⟨size F L B / α (algebraMap A K d), fun c U hU => ?_⟩
  have eq : c • B = d • U := by
    ext x
    apply IsFractionRing.injective A K
    simp [hB,hU,mul_left_comm]
  rw [← mul_div_assoc, div_eq_iff pos.ne', mul_comm (size F L U), ha, ha,
    ← smul_size, ← smul_size, eq]

def quote (L : Layout S X) (T : X → K) : ℝ :=
  (quote_exists F α ha L T).choose

theorem quote_spec (L : Layout S X) (T : X → K) (c : A) (U : X → A)
    (eq : ∀ x, algebraMap A K (U x) = algebraMap A K c * T x) :
    α (algebraMap A K c) * quote F α ha L T = size F L U :=
  (quote_exists F α ha L T).choose_spec c U eq

theorem of_ring (L : Layout S X) (U : X → A) :
    quote F α ha L (algebraMap A K ∘ U) = size F L U := by
  simpa using quote_spec F α ha L (algebraMap A K ∘ U) 1 U (by simp)

theorem quote_nonneg (L : Layout S X) (T : X → K) : 0 ≤ quote F α ha L T := by
  let := Fintype.ofFinite X
  obtain ⟨d,B,hd,hB⟩ := clear A T
  apply nonneg_of_mul_nonneg_right _ (α.pos hd)
  rw [quote_spec F α ha L T d B hB]
  exact nonneg F L B

theorem quote_zero (L : Layout S X) (T : X → K) :
    quote F α ha L T = 0 ↔ T = 0 := by
  let := Fintype.ofFinite X
  constructor
  · intro h
    obtain ⟨d,B,hd,hB⟩ := clear A T
    have e := quote_spec F α ha L T d B hB
    rw [h, mul_zero] at e
    ext x
    have le := (entry F L B x).trans e.ge
    rw [← ha, hB, map_mul] at le
    exact (α.eq_zero).mp (le_of_mul_le_mul_left (by simpa using le) (α.pos hd)
      |>.antisymm (α.nonneg _))
  rintro rfl
  simpa [zero_size, Function.comp_def] using! of_ring F α ha L (0 : X → A)

end V88.Format
