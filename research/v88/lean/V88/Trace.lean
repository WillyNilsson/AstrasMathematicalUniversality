import V88.Extend

/-!
Bounded rows detecting every nonzero scalar in a finite extension of number
fields. One uses the traces after multiplication by a fixed integral basis.
-/

open Finset NumberField Tensor Real
open scoped NumberField.House

noncomputable section

namespace V88.Trace

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem house_bound (x : L) :
    house (Algebra.trace K L x) ≤ Module.finrank K L * house x := by
  refine house_le_iff_forall_embedding.mpr ?_
  intro σ
  let : Algebra K ℂ := σ.toAlgebra
  change ‖algebraMap K ℂ (Algebra.trace K L x)‖ ≤ _
  rw [trace_eq_sum_embeddings ℂ]
  calc _ ≤ ∑ _ : L →ₐ[K] ℂ, house x :=
            norm_sum_le_of_le _ fun τ _ => norm_embedding_le_house x τ
       _ = _ := by simp [AlgHom.card]

def row (u a : 𝓞 L) : 𝓞 K :=
  ⟨Algebra.trace K L ((u : L) * (a : L)),
    Algebra.isIntegral_trace ((show IsIntegral ℤ (u : L) from u.2).mul
      (show IsIntegral ℤ (a : L) from a.2))⟩

theorem row_cast (u a : 𝓞 L) :
    algebraMap (𝓞 K) K (row K L u a) = Algebra.trace K L ((u : L) * (a : L)) := rfl

omit [NumberField K] [NumberField L] in
theorem integral_map (a : 𝓞 K) :
    algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) a) = algebraMap K L (a : K) := by
  rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

theorem map_norm (a : 𝓞 K) :
    ‖algebraMap (𝓞 K) (𝓞 L) a‖ ≤ ‖a‖ := by
  rw [House.norm_eq_house, House.norm_eq_house, RingOfIntegers.coe_eq_algebraMap, integral_map]
  exact house_map_le (K := K) (L := L) (algebraMap K L) (a : K)

omit [NumberField K] [NumberField L] in
theorem map_injective : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) := by
  intro a b eq
  have h := congrArg (algebraMap (𝓞 L) L) eq
  rw [integral_map, integral_map] at h
  exact RingOfIntegers.ext ((algebraMap K L).injective h)

theorem row_dot {X : Type} [Fintype X] (u : 𝓞 L) (φ : X → 𝓞 L) (T : X → 𝓞 K) :
    row K L u (φ ⬝ᵥ (algebraMap (𝓞 K) (𝓞 L)) ∘ T) = row K L u ∘ φ ⬝ᵥ T := by
  apply RingOfIntegers.coe_injective
  simp only [row_cast, dotProduct, Function.comp_apply, RingOfIntegers.coe_eq_algebraMap,
    map_sum, map_mul, integral_map, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_comm _ (algebraMap K L _), ← Algebra.smul_def,
    map_smul, smul_eq_mul, mul_comm]

theorem row_norm (u a : 𝓞 L) :
    ‖row K L u a‖ ≤ (Module.finrank K L * ‖u‖) * ‖a‖ := by
  rw [House.norm_eq_house, House.norm_eq_house, House.norm_eq_house, mul_assoc]
  exact (house_bound K L ((u : L) * (a : L))).trans
    (mul_le_mul_of_nonneg_left (house_mul_le _ _) (by positivity))

abbrev I (L : Type) [Field L] [NumberField L] := Module.Free.ChooseBasisIndex ℤ (𝓞 L)

theorem separates (z : 𝓞 L) (ne : z ≠ 0) :
    ∃ i : I L, row K L (RingOfIntegers.basis L i) z ≠ 0 := by
  by_contra! h
  have vanish (i) : Algebra.trace K L ((z : L) * integralBasis L i) = 0 := by
    rw [mul_comm, integralBasis_apply]
    have eq := congrArg (algebraMap (𝓞 K) K) (h i)
    rwa [row_cast, map_zero] at eq
  have zero : (z : L) = 0 := by
    apply (traceForm_nondegenerate K L).1
    intro x
    rw [Algebra.traceForm_apply, ← (integralBasis L).sum_repr x, mul_sum, map_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [mul_smul_comm, LinearMap.map_smul_of_tower, vanish, smul_zero]
  exact ne (RingOfIntegers.ext (by simpa using zero))

end V88.Trace
