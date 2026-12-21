import V88.LogHull
import Mathlib.RingTheory.Valuation.ExtendToLocalization

/-! Fraction-field expansion in integral form and isometric change of scalars. -/

open Finset Tensor Real
open scoped nonZeroDivisors

noncomputable section

namespace V88.Weighted

variable {A B X J : Type} [ValuedSeminormedRing A] [ValuedSeminormedRing B]
    [Fintype X] [Fintype J]

/-- A cleared expansion has a common denominator of nonzero absolute value. -/
def Cleared (R : J → X → A) (S : X → A) (x : ℝ) (y : J → ℝ) : Prop :=
  ∃ (d : A) (u : J → A), 0 < (abv A d : ℝ) ∧
    (∀ j, (abv A (u j) : ℝ) ≤ abv A d * exp (x-y j)) ∧
    ∀ i, d * S i = ∑ j, u j * R j i

theorem clear_expansion [IsDomain A] {K : Type} [Field K]
    [Algebra A K] [IsFractionRing A K] (α : AbsoluteValue K ℝ)
    (na : IsNonarchimedean α)
    (compatible : ∀ a : A, α (algebraMap A K a) = (abv A a : ℝ))
    {R : J → X → A} {S : X → A} {x : ℝ} {y : J → ℝ} (h : Strict R S x y) :
    Cleared R S x y := by
  obtain ⟨c, hc, eq⟩ := (strict_iff α na compatible R S x y).mp h
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples A⁰ univ c
  have pick (j : J) : ∃ a : A, algebraMap A K a = algebraMap A K d * c j := by
    obtain ⟨a, ha⟩ := hd j (mem_univ j)
    exact ⟨a, by simpa [Algebra.smul_def] using ha⟩
  choose u hu using pick
  refine ⟨d, u, ?_, ?_, ?_⟩
  · rw [← compatible]
    exact α.pos (IsLocalization.map_units K d).ne_zero
  · intro j
    rw [← compatible, ← compatible, hu, map_mul]
    exact mul_le_mul_of_nonneg_left (hc j) (α.nonneg _)
  · intro i
    apply IsFractionRing.injective A K
    have e := congrFun eq i
    simp only [lift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
    simp only [map_mul, map_sum, hu, e, mul_sum, mul_assoc]


/-- The extension is supplied by Mathlib, once the given valuation is faithful. -/
theorem faithful [IsDomain A] (ker : ∀ a : A, abv A a = 0 → a = 0)
    {R : J → X → A} {S : X → A} {x : ℝ} {y : J → ℝ} (h : Strict R S x y) :
    Cleared R S x y := by
  have good : A⁰ ≤ (abv A).supp.primeCompl := by
    intro a ha
    exact fun bad => (mem_nonZeroDivisors_iff_ne_zero.mp ha) (ker _ bad)
  let v := (abv A).extendToLocalization good (FractionRing A)
  have ul (a b) : (v (a+b) : ℝ) ≤ max (v a : ℝ) (v b : ℝ) := by
    rw [← NNReal.coe_max, NNReal.coe_le_coe]
    exact v.map_add _ _
  let α : AbsoluteValue (FractionRing A) ℝ := {
    toFun := fun a => v a
    map_mul' := by intros; simp [map_mul]
    nonneg' := fun a => (v a).coe_nonneg
    eq_zero' := by intro a; simp [v.zero_iff]
    add_le' := fun a b => (ul a b).trans (max_le
      (le_add_of_nonneg_right (v b).coe_nonneg)
      (le_add_of_nonneg_left (v a).coe_nonneg)) }
  refine clear_expansion α ul ?_ h
  intro a
  change (v (algebraMap A (FractionRing A) a) : ℝ) = _
  simp [v]

omit [Fintype X] in
theorem on_extension (f : A →+* B) (iso : ∀ a, abv B (f a) = abv A a)
    {R : J → X → A} {S : X → A} {x : ℝ} {y : J → ℝ} (h : Cleared R S x y) :
    Cleared (fun j => f ∘ R j) (f ∘ S) x y := by
  obtain ⟨d, u, hd, hu, eq⟩ := h
  refine ⟨f d, f ∘ u, by rwa [iso], ?_, ?_⟩
  · intro j
    simpa [iso] using hu j
  · intro i
    simpa using congrArg f (eq i)

theorem restore {R : J → X → A} {S : X → A} {x : ℝ} {y : J → ℝ}
    (h : Cleared R S x y) : Strict R S x y := by
  classical
  obtain ⟨d, u, hd, hu, eq⟩ := h
  intro ψ t ht
  have total : d * (ψ ⬝ᵥ S) = ∑ j, u j * (ψ ⬝ᵥ R j) := by
    simp only [dotProduct, mul_sum]
    rw [sum_comm (f := fun j i => u j * (ψ i * R j i))]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, eq, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  apply lt_of_mul_lt_mul_left _ hd.le
  rw [← NNReal.coe_mul, ← map_mul, total]
  have ul : IsNonarchimedean (fun a : A => (abv A a : ℝ)) := by
    intro a b
    simpa only [← NNReal.coe_max, NNReal.coe_le_coe] using (abv A).map_add a b
  rcases (univ : Finset J).eq_empty_or_nonempty with nil | full
  · rw [nil, sum_empty, map_zero, NNReal.coe_zero]
    exact mul_pos hd (exp_pos _)
  · refine lt_of_le_of_lt (ul.apply_sum_le_sup full) ?_
    refine (sup'_lt_iff _).mpr ?_
    intro j _
    rw [map_mul, NNReal.coe_mul]
    calc _ ≤ (abv A d * exp (x-y j)) * (abv A (ψ ⬝ᵥ R j) : ℝ) :=
              mul_le_mul_of_nonneg_right (hu j) (by positivity)
         _ < (abv A d * exp (x-y j)) * exp (y j + t) :=
              mul_lt_mul_of_pos_left (ht j) (mul_pos hd (exp_pos _))
         _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

theorem strict_change [IsDomain A] (ker : ∀ a : A, abv A a = 0 → a = 0)
    (f : A →+* B) (iso : ∀ a, abv B (f a) = abv A a)
    (R : J → X → A) (S : X → A) (x : ℝ) (y : J → ℝ) :
    Strict (fun j => f ∘ R j) (f ∘ S) x y ↔ Strict R S x y := by
  refine ⟨?_, fun h => restore (on_extension f iso (faithful ker h))⟩
  intro h ψ t ht
  have h' := h (f ∘ ψ) t
  simpa only [← RingHom.map_dotProduct, iso] using
    h' (fun j => by simpa only [← RingHom.map_dotProduct, iso] using ht j)

end V88.Weighted
