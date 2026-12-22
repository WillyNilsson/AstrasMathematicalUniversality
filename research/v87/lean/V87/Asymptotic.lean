import V87.Realization
import V87.Profiles
import V87.Scalar

/-!
Limit and finite-scale laws in the same model. The real profile uses
the Busemann functions of the OpenAI CAT rays. Only the arithmetic
height caps are needed for asymptotics, along with metric closure.
-/

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open CatZeroCone Filter Topology NumberField IsDedekindDomain FiltrationCone Finset
open scoped NNReal RealInnerProductSpace

namespace V87
noncomputable section

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L}
  {x y : X} {A B C : ℝ}

namespace Rees

variable (P : HeightOneSpectrum (𝓞 L))

theorem speed (x : X) : (ray P x).speed = ‖x‖ := (specializes P).speed x

theorem profile (x y : X) (s : ℝ≥0) :
    Profiles.f (ray P x) (ray P y) s = (s : ℝ) + P.pairing.pair y (s • x) := by
  rw [Profiles.evaluate, ray_apply, sub_eq_add_neg, bus]

/-- At one fixed prime the normalized profile recovers the generic
inner product. With unit speeds its limiting slope is 2 − d²/2. -/
theorem profile_limit (hx : x ∈ closure (finiteLocus X))
    (hy : y ∈ closure (finiteLocus X)) :
    Tendsto (fun s : ℝ≥0 => Profiles.f (ray P x) (ray P y) s / (s : ℝ))
      atTop (𝓝 (1 + ⟪x,y⟫)) := by
  rw [inner_comm]
  refine (tendsto_const_nhds.add (recover_inner P hy hx)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with s h
  rw [profile, add_div, div_self (NNReal.coe_pos.mpr h).ne']

/-- The profile bound applies directly to the scaled Rees distances.
It involves both ordered pairings, with no symmetry assumption. -/
theorem profile_upper (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {s t : ℝ≥0} (st : s ≤ t) :
    reesDistance P (s • x) (t • y) ^ 2 ≤ ((s : ℝ) + t)^2 - 2 *
      (((t : ℝ) - s) * Profiles.f (ray P x) (ray P y) s +
        (∫ u in (0 : ℝ)..(s : ℝ), Profiles.f (ray P x) (ray P y) u) +
        (∫ u in (0 : ℝ)..(s : ℝ), Profiles.f (ray P y) (ray P x) u)) := by
  have cmp := Profiles.upper ((speed P x).trans hx) ((speed P y).trans hy)
    ((specializes P).origin x y) st
  rwa [ray_apply, ray_apply, point_dist] at cmp

/-- An opposite pair has a first-order rather than square-root loss
estimate. No extra local references are used. -/
theorem opposite_budget (hx : (filtration X).Cap x A) (hy : (filtration X).Cap y B)
    (ux : ‖x‖ = 1) (uy : ‖y‖ = 1) (opp : x ∔ y = 0)
    (S : Finset (HeightOneSpectrum (𝓞 L))) (s : HeightOneSpectrum (𝓞 L) → ℝ≥0) :
    ∑ p ∈ S, p.normalizedLogNorm * (2 * (s p : ℝ) -
        reesDistance p (s p • x) (s p • y)) ≤ A + B := by
  refine le_trans ?_ ((gain_le hx hy cap_zero_floor S (fun p => s p • x)).trans_eq (sub_zero _))
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ p.normalizedLogNorm_pos.le
  have lower := Profiles.lower (ray p x) (ray p y) ((speed p y).trans uy) (s p) (s p)
  rw [profile, ray_apply, ray_apply, point_dist] at lower
  rw [gain, ray_pair, ux, opp, p.pairing.zero_left]
  linarith only [lower]

end Rees
end
end V87
