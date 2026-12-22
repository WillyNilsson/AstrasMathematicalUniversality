import V88.LowerRule
import Mathlib.Tactic.FieldSimp

/-! Regularization on powers. The join estimate will be recovered
separately, with exactly the original constant. -/
namespace V88.Lower
open Set Filter Topology
noncomputable section

variable {M : Type*} [CommMonoid M] {R : Rule M} {C : ℝ} {f : M → ℝ}

theorem times {k : ℕ} (hk : k ≠ 0) : Tendsto (fun n : ℕ => k*n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk.bot_lt) tendsto_id

namespace Weak
variable (h : Weak R C f)

include h in
theorem seq (x : M) : Subadditive (fun n : ℕ => f (x^n)) := by
  intro i j
  simp only [pow_add]
  exact h.sub _ _

include h in
theorem bot (x : M) : BddBelow (range fun n : ℕ => f (x^n) / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (h.nn _) (Nat.cast_nonneg _)

def rate (x : M) := (h.seq x).lim

theorem limit (x : M) : Tendsto (fun n : ℕ => f (x^n) / n) atTop (𝓝 (h.rate x)) :=
  (h.seq x).tendsto_lim (h.bot x)

theorem rate_le (x : M) : h.rate x ≤ f x := by
  simpa [rate] using (h.seq x).lim_le_div (h.bot x) (one_ne_zero : (1 : ℕ) ≠ 0)

theorem rate_nn (x : M) : 0 ≤ h.rate x :=
  ge_of_tendsto (h.limit x) (Eventually.of_forall fun _ => div_nonneg (h.nn _) (Nat.cast_nonneg _))

theorem rate_mono {x y : M} (r : R.rel x y) : h.rate x ≤ h.rate y :=
  le_of_tendsto_of_tendsto' (h.limit x) (h.limit y) fun n =>
    div_le_div_of_nonneg_right (h.mono (Rule.powers r n)) (Nat.cast_nonneg _)

theorem rate_sub (x y : M) : h.rate (x*y) ≤ h.rate x + h.rate y := by
  refine le_of_tendsto_of_tendsto' (h.limit _) ((h.limit _).add (h.limit _)) fun n => ?_
  rw [mul_pow, ← add_div]
  exact div_le_div_of_nonneg_right (h.sub _ _) (Nat.cast_nonneg _)

theorem rate_unit : h.rate 1 = 0 :=
  ((h.rate_le 1).trans_eq h.unit).antisymm (h.rate_nn _)

theorem rate_power (x : M) (k : ℕ) : h.rate (x^k) = k * h.rate x := by
  by_cases hk : k = 0
  · simp [hk,h.rate_unit]
  refine tendsto_nhds_unique (h.limit _) ((((h.limit x).comp (times hk)).const_mul
    (k : ℝ)).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  change k * (f (x^(k*n)) / ((k*n : ℕ) : ℝ)) = _
  rw [pow_mul, Nat.cast_mul]
  field_simp

theorem upper (x : M) {r : ℝ} (hr : h.rate x < r) :
    ∃ B, ∀ n : ℕ, f (x^n) ≤ n*r + B := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((h.limit x).eventually (gt_mem_nhds hr))
  let N := a+1
  refine ⟨f (x^N),fun n => ?_⟩
  rcases le_or_gt N n with hn|hn
  · have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by unfold N at hn; omega)
    have h1 := (div_lt_iff₀ hp).mp (ha n (by unfold N at hn; omega))
    linarith [h.nn (x^N)]
  · have h1 : R.rel (x^n) (x^N) := by
      conv_rhs => rw [← Nat.add_sub_of_le hn.le, pow_add]
      simpa only [mul_one] using R.mul (R.refl (x^n)) (R.one (x^(N-n)))
    exact (h.mono h1).trans (le_add_of_nonneg_left
      (mul_nonneg (Nat.cast_nonneg _) ((h.rate_nn x).trans hr.le)))

end Weak
end
end V88.Lower
