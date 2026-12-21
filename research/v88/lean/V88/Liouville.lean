import V88.Distinct
import V88.LocalBounds
import V88.PrimeFamily

/-! Full AAC Liouville is equivalent to ground-ring tests with distinct
primes, arbitrary rates and a separate test for the trivial valuation.
The statement does not require minimality or homogeneity. -/

open NumberField IsDedekindDomain Real Tensor Finset
open scoped NNReal Classical

noncomputable section

namespace V88.Places

variable {K : Type} [Field K] [NumberField K]
    (F : GeodesicFunctional (𝓞 K)) (a : TensorClass (𝓞 K) Plane)

def implied (v : ValuedPoint (𝓞 K)) (u : ℝ) : Prop :=
  (a,u) ∈ v.localLogBounds F.logBounds

def GroundTests : Prop :=
  ∀ (T : TensorClass (𝓞 K) Plane) (h : ℝ), 0 < F T → T.mass ≤ exp h →
    Distinct (log (F T)) h (implied F T)

private theorem applied (good : F.ObeysLiouville) (pos : 0 < F a)
    {h : ℝ} (small : a.mass ≤ exp h) (W : WeightedValuedPoints K) (u : W.ι → ℝ)
    (hu : ∀ i, (a, u i) ∈ (W.valuedPoint i).localLogBounds F.logBounds) :
    log (F a) ≤ ∑ i, W.weight i * u i + W.massCoeff * h := by
  apply (Real.log_le_iff_le_exp pos).mpr
  change (a, ∑ i, W.weight i * u i + W.massCoeff * h) ∈ F.logBounds
  apply good W
  exact ⟨h,small,u,hu,rfl⟩

theorem necessary (good : F.ObeysLiouville) : GroundTests F := by
  intro T h pos small
  constructor
  · intro v u tr ok
    have result := applied F T good pos small (single v tr 0 le_rfl) (fun _ => u)
      (fun _ => ok)
    change log (F T) ≤ (∑ _ : Unit, (1 : ℝ)*u) + 0*h at result
    simpa using result
  intro S v t u ht hv hu
  rcases S.eq_empty_or_nonempty with emp | ex
  · subst S
    have ok : implied F T (trivialPoint K) (log (F T)) :=
      (trivialPoint K).subset_localLogBounds (show (T, log (F T)) ∈ F.logBounds from
        le_exp_log _)
    have result := applied F T good pos small
      (single _ trivial_ok 1 zero_le_one) (fun _ => log (F T)) (fun _ => ok)
    change log (F T) ≤ (∑ _ : Unit, (1 : ℝ)*log (F T)) + 1*h at result
    simpa using result
  let D := ∑ p : S, p.val.normalizedLogNorm / t p
  have posD : 0 < D :=
    sum_pos (fun p _ => div_pos p.val.normalizedLogNorm_pos (ht p))
      (by obtain ⟨p,hp⟩ := ex; exact ⟨⟨p,hp⟩,mem_univ _⟩)
  let W := family S v t (D := D) rfl posD ht hv
  have res := applied F T good pos small W u hu
  have id : D * log (F T) = ∑ p : S, p.val.normalizedLogNorm / t p * log (F T) :=
    sum_mul ..
  have cancel : D * (∑ i, W.weight i * u i + W.massCoeff * h) =
      (∑ p : S, p.val.normalizedLogNorm / t p * u p) + h := by
    change D * (∑ p : S, D⁻¹ * (p.val.normalizedLogNorm / t p) * u p + D⁻¹ * h) = _
    rw [mul_add,mul_sum, mul_inv_cancel_left₀ posD.ne']
    congr 1
    apply sum_congr rfl
    intro p _
    rw [← mul_assoc, mul_inv_cancel_left₀ posD.ne']
  have cmp := mul_le_mul_of_nonneg_left res posD.le
  rw [id,cancel,← sub_le_iff_le_add',← sum_sub_distrib] at cmp
  refine le_trans (le_of_eq ?_) cmp
  apply sum_congr rfl
  intro p _
  ring

theorem sufficient (test : GroundTests F) : F.ObeysLiouville := by
  intro W q hq
  obtain ⟨T,b⟩ := q
  obtain ⟨h,small,u,hu,eq⟩ := hq
  change F T ≤ exp b
  rcases le_or_gt (F T) 0 with hz | pos
  · exact hz.trans (exp_nonneg _)
  rw [← Real.log_le_iff_le_exp pos]
  have ok : ∀ i, 0 < W.weight i → implied F T (base W i) (u i) :=
    fun i hi => (restrict_local W i hi (T,u i) F.logBounds).mp (hu i)
  exact (aggregate W (test T h pos small) u ok).trans_eq eq

theorem iff_ground : F.ObeysLiouville ↔ GroundTests F :=
  ⟨necessary F, sufficient F⟩

end V88.Places
