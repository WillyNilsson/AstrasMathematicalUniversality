import V88.Weighted

/-!
The strict thresholds and ring-valued rows of the AAC hull become an ordinary
coefficient expansion over the fraction field when every row is available.
-/

open Finset Tensor Real
open scoped nonZeroDivisors

noncomputable section

namespace V88.Weighted

variable {K A X J : Type} [Field K] [ValuedSeminormedRing A] [IsDomain A]
    [Algebra A K] [IsFractionRing A K] [Fintype X]

def lift (K : Type) [Field K] [Algebra A K] (v : X → A) : X → K :=
  fun i => algebraMap A K (v i)

theorem clear (A : Type) [ValuedSeminormedRing A] [IsDomain A] [Algebra A K]
    [IsFractionRing A K] (φ : (X → K) →ₗ[K] K) :
    ∃ d : K, d ≠ 0 ∧ ∃ ψ : X → A, ∀ T : X → A,
      d * φ (lift K T) = algebraMap A K (ψ ⬝ᵥ T) := by
  classical
  let e := Pi.basisFun K X
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples A⁰ univ (fun i => φ (e i))
  have pick (i : X) : ∃ a : A, algebraMap A K a = algebraMap A K b * φ (e i) := by
    obtain ⟨a, ha⟩ := hb i (mem_univ i)
    exact ⟨a, by simpa [Algebra.smul_def] using ha⟩
  choose ψ hψ using pick
  refine ⟨algebraMap A K b, (IsLocalization.map_units K b).ne_zero, ψ, ?_⟩
  intro T
  have rep := e.sum_repr (lift K T)
  rw [← rep, map_sum, mul_sum, dotProduct, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul, hψ]
  simp [e, lift, mul_comm, mul_left_comm]

/-- The strict test on all rows, with x including the allowed loss. -/
def Strict (R : J → X → A) (S : X → A) (x : ℝ) (y : J → ℝ) : Prop :=
  ∀ ψ : X → A, ∀ t : ℝ, (∀ j, (abv A (ψ ⬝ᵥ R j) : ℝ) < exp (y j + t)) →
    (abv A (ψ ⬝ᵥ S) : ℝ) < exp (x + t)

variable (α : AbsoluteValue K ℝ) (na : IsNonarchimedean α)
    (compatible : ∀ a : A, α (algebraMap A K a) = (abv A a : ℝ)) [Fintype J]

include compatible

theorem to_tests (R : J → X → A) (S : X → A) (x : ℝ) (y : J → ℝ)
    (h : Strict R S x y) :
    Tests α univ (fun j => exp (x - y j)) (fun j => lift K (R j)) (lift K S) := by
  intro φ ne
  obtain ⟨d, nd, ψ, eq⟩ := clear A φ
  have scaled (T) : α d * α (φ (lift K T)) = (abv A (ψ ⬝ᵥ T) : ℝ) := by
    rw [← map_mul, eq, compatible]
  have pos := mul_pos (α.pos nd) (α.pos ne)
  by_contra! no
  let t := log (α d * α (φ (lift K S))) - x
  have small (j) : (abv A (ψ ⬝ᵥ R j) : ℝ) < exp (y j + t) := by
    rw [← scaled, show y j + t = log (α d * α (φ (lift K S))) - (x - y j) by
      unfold t; ring, exp_sub, exp_log pos, lt_div_iff₀ (exp_pos _)]
    rw [mul_assoc, mul_comm _ (exp _)]
    exact mul_lt_mul_of_pos_left (no j (mem_univ _)) (α.pos nd)
  have impossible := h ψ t small
  rw [← scaled, show x+t = log (α d * α (φ (lift K S))) by unfold t; ring,
    exp_log pos] at impossible
  exact lt_irrefl _ impossible

omit [IsDomain A] [IsFractionRing A K] in
theorem from_tests (R : J → X → A) (S : X → A) (x : ℝ) (y : J → ℝ)
    (test : Tests α univ (fun j => exp (x - y j)) (fun j => lift K (R j)) (lift K S)) :
    Strict R S x y := by
  intro ψ t h
  let φ : (X → K) →ₗ[K] K :=
    ∑ i, algebraMap A K (ψ i) • LinearMap.proj i
  have eq (T : X → A) : α (φ (lift K T)) = (abv A (ψ ⬝ᵥ T) : ℝ) := by
    rw [← compatible]
    congr 1
    simp [φ, LinearMap.sum_apply, dotProduct, lift, Algebra.smul_def]
  rw [← eq]
  by_cases ne : φ (lift K S) = 0
  · rw [ne, map_zero]
    exact exp_pos _
  obtain ⟨j, _, bd⟩ := test φ ne
  simp only [eq (R j)] at bd
  refine lt_of_le_of_lt bd ?_
  calc _ < exp (x - y j) * exp (y j + t) :=
           mul_lt_mul_of_pos_left (h j) (exp_pos _)
       _ = exp (x + t) := by rw [← exp_add]; congr 1; ring

include na

/-- This uses all the strict tests of a single zero-seminorm AAC hull,
including the case of no alternatives. -/
theorem strict_iff (R : J → X → A) (S : X → A) (x : ℝ) (y : J → ℝ) :
    Strict R S x y ↔
      ∃ c : J → K, (∀ j, α (c j) ≤ exp (x-y j)) ∧
        lift K S = ∑ j, c j • lift K (R j) := by
  rw [show Strict R S x y ↔ Tests α univ (fun j => exp (x - y j))
        (fun j => lift K (R j)) (lift K S) from
    ⟨to_tests α compatible R S x y, from_tests α compatible R S x y⟩,
    iff_expansion α na _ _ _ _ (by intros; positivity)]
  simp [Expansion]

end V88.Weighted
