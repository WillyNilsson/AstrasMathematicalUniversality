import V88.Local

/-!
Scalar prices are exact even without inverses in the coefficient ring.
Apply the same box to the scalar and to one, and cancel the real size
of the scalar after applying a form.
-/

open Tensor TensorClass Partitions Real
open scoped Pointwise

noncomputable section

namespace V88.Value

variable {K V : Type} [ValuedSeminormedRing K]

theorem reverse_scalar (c : K) (h : 0 < (abv K c : ℝ)) :
    ((scalar (1 : K) : TensorClass K V), (0 : ℝ)) ≼
      {(scalar c, log (abv K c))} := by
  refine .of_polynomial (by simp) 0 fun k => ?_
  rw [Set.nsmul_singleton, Prod.smul_mk, Prod.smul_mk, ← classOf_pow,
    ← classOf_pow, nsmul_zero, nsmul_eq_mul, pow_zero, Nat.cast_one, log_one]
  rintro W X _ g τ _ ⟨E, box, rfl⟩
  let S := fibreSum E (1 : (Fin k → Unit) → K)
  refine ⟨Unit, inferInstance, fun _ => _, fun _ => c ^ k • S, by simp,
    fun _ => rfl, fun _ => ⟨E, box, ?_⟩, ?_⟩
  · rw [← map_smul]
    ext
    simp
  intro φ b _ t small
  have ht := small ()
  change (abv K (φ ⬝ᵥ c ^ k • S) : ℝ) < exp (k * log (abv K c) + t) at ht
  rw [dotProduct_smul, smul_eq_mul, map_mul, map_pow, NNReal.coe_mul,
    NNReal.coe_pow, exp_add, exp_nat_mul, exp_log h] at ht
  have le := lt_of_mul_lt_mul_left ht (pow_nonneg h.le k)
  simpa [S] using! le

theorem scalar_eq (F : Functional K V) (c : K) : F (scalar c) = (abv K c : ℝ) := by
  refine (F.apply_scalar_le c).antisymm ?_
  rcases (NNReal.coe_nonneg (abv K c)).eq_or_lt with h | h
  · exact h ▸ F.nonneg _
  have bound := F.isAsympMonotone.le_mul_exp (reverse_scalar c h)
    (div_nonneg (F.nonneg (scalar c)) h.le) (by
      rintro _ rfl
      simp [exp_log h, h.ne'])
  change F 0 ≤ _ * exp 0 at bound
  rw [F.apply_zero, exp_zero, mul_one, le_div_iff₀ h, one_mul] at bound
  exact bound

end V88.Value
