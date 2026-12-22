import V88.FieldPrice

/-! Specialization to the AAC absolute value on algebraic integers. -/

open Tensor TensorClass Partitions
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

noncomputable section

namespace V88.Format

open NumberField
variable {K S X : Type} [Field K] [NumberField K] [Nonempty S]

theorem trivial_compatible (a : 𝓞 K) :
    trivAV K (algebraMap (𝓞 K) K a) = (abv (𝓞 K) a : ℝ) := by
  classical
  by_cases h : a = 0
  · simp [h]
  have ha := (map_ne_zero_iff (algebraMap (𝓞 K) K)
    (IsFractionRing.injective (𝓞 K) K)).mpr h
  simp [trivAV_apply, abv, Valuation.one_apply_of_ne_zero h, ha]

variable (F : Functional (𝓞 K) S)

def globalPrice : Price (rate F) (trivAV K) :=
  price F (trivAV K) trivial_compatible (trivAV_ultra K)

theorem integer_value [Finite X] (L : Layout S X) (T : X → 𝓞 K) :
    (globalPrice F).val L (algebraMap (𝓞 K) K ∘ T) = logBot (size F L T) :=
  on_ring F (trivAV K) trivial_compatible (trivAV_ultra K) L T

theorem clear_value [Finite X] (L : Layout S X) (T : X → K) (U : X → 𝓞 K)
    (c : 𝓞 K) (hc : algebraMap (𝓞 K) K c ≠ 0)
    (h : ∀ x, algebraMap (𝓞 K) K (U x) = algebraMap (𝓞 K) K c * T x) :
    (globalPrice F).val L T = logBot (size F L U) := by
  have he := quote_spec F (trivAV K) trivial_compatible L T c U h
  rw [trivAV_eq_one hc, one_mul] at he
  exact congrArg logBot he

end V88.Format
