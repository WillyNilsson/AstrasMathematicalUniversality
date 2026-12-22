import V88.Charges
import V88.Change

/-! On bounds with coefficients from the ground ring, an auxiliary
algebra of a positive-weight valued point adds no new implications.
Use the zero seminorm only on the rings used for the local test. -/

open NumberField Tensor TensorClass Real
open scoped NNReal Classical

noncomputable section

namespace V88.Places

variable {K P : Type} [Field K] [NumberField K]
variable {A : Type} [CommRing A] [Algebra (𝓞 K) A]

private abbrev ground (v : ValuedPoint (𝓞 K)) : ValuedSeminormedRing (𝓞 K) :=
  { (inferInstance : CommRing (𝓞 K)),
    (0 : AddGroupSeminorm (𝓞 K)).toSeminormedAddCommGroup with
    norm_mul_le _ _ := (mul_zero _).ge
    abv := v.val
    norm_one_le := zero_le_one }

omit [NumberField K] in
theorem local_iff (w : ValuedPoint A) (v : ValuedPoint (𝓞 K))
    (hv : ∀ a : 𝓞 K, w.val (algebraMap (𝓞 K) A a) = v.val a)
    (ker : ∀ a : 𝓞 K, a ≠ 0 → v.val a ≠ 0)
    (p : TensorClass (𝓞 K) P × ℝ) (D : Set (TensorClass (𝓞 K) P × ℝ)) :
    p ∈ w.localLogBounds D ↔ p ∈ v.localLogBounds D := by
  have domain : IsDomain (𝓞 K) := inferInstance
  let _ := ground v
  have _ : IsDomain (𝓞 K) := domain
  have faith (a : 𝓞 K) (h : abv (𝓞 K) a = 0) : a = 0 := by
    by_contra ha
    exact ker a ha h
  have iso (a : 𝓞 K) : abv w.Ω (algebraMap (𝓞 K) w.Ω a) = abv (𝓞 K) a :=
    (w.abv_algebraMap a).trans (hv a)
  have old (a : 𝓞 K) : abv v.Ω (algebraMap (𝓞 K) v.Ω a) = abv (𝓞 K) a :=
    v.abv_algebraMap a
  exact (Change.relation _ iso faith (fun _ => rfl) w.norm_eq_zero p D).trans
    (Change.relation _ old faith (fun _ => rfl) v.norm_eq_zero p D).symm

theorem restrict_local (W : WeightedValuedPoints K) (i : W.ι) (hi : 0 < W.weight i)
    (p : TensorClass (𝓞 K) P × ℝ) (D : Set (TensorClass (𝓞 K) P × ℝ)) :
    p ∈ (W.valuedPoint i).localLogBounds D ↔ p ∈ (base W i).localLogBounds D :=
  local_iff (W.valuedPoint i) (base W i) (fun _ => rfl) (faithful W i hi) p D

end V88.Places
