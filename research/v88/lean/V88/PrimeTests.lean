import V88.Liouville

/-! The trivial valuation contributes no tensor restriction. The
remaining test uses the ground ring and at most one rate per prime. -/

open NumberField IsDedekindDomain Real Tensor TensorClass Finset
open scoped NNReal Classical Pointwise

noncomputable section

namespace V88.Places

variable {K : Type} [Field K] [NumberField K]
    (F : GeodesicFunctional (𝓞 K)) (a : TensorClass (𝓞 K) Plane)

theorem trivial_bound {v : ValuedPoint (𝓞 K)} (tr : Trivial v)
    {u : ℝ} (hu : implied F a v u) : F a ≤ exp u := by
  let W := single v tr 0 le_rfl
  have data : (a,u) ∈ W.adelicLogBounds F.logBounds := by
    refine ⟨log a.mass, le_exp_log _, fun _ => u, fun _ => hu, ?_⟩
    change (∑ _ : Unit, (1 : ℝ) * u) + 0 * log a.mass = u
    simp
  have init : (a,u) ≼ W.adelicLogBounds F.logBounds := isAsympRestriction_of_mem data
  have rel := WeightedValuedPoints.isAsympRestriction_massCoeff_of_adelicLogBounds init
  have he : W.massCoeff = 0 := rfl
  rw [he] at rel
  have here := F.toFunctional.isAsympMonotone.le_exp (p := (a,u))
    (B := (F.logBounds : Set _)) rel (fun _ h => h)
  exact here

def PrimeTests : Prop :=
  ∀ (T : TensorClass (𝓞 K) Plane) (h : ℝ), 0 < F T → T.mass ≤ exp h →
  ∀ (S : Finset (Prime K)) (v : S → ValuedPoint (𝓞 K)) (t u : S → ℝ),
    (∀ p, 0 < t p) → (∀ p, AtRate (v p) p (t p)) →
    (∀ p, implied F T (v p) (u p)) →
    ∑ p : S, p.val.normalizedLogNorm * ((log (F T) - u p) / t p) ≤ h

theorem iff_primes : F.ObeysLiouville ↔ PrimeTests F := by
  constructor
  · intro good T h pos small
    exact (necessary F good T h pos small).2
  · intro tests
    exact sufficient F fun T h pos small =>
      ⟨fun _ _ tr hu => (log_le_iff_le_exp pos).mpr (trivial_bound F T tr hu),
        tests T h pos small⟩

end V88.Places
