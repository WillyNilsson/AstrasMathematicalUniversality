import V88.GapPeak
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Recover the strict upper tail directly from the absolute deviations.
Choosing a forward difference keeps atoms at the threshold out. -/
namespace V88.Gap
open MeasureTheory Set Real Filter Topology
noncomputable section

def step (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
def ramp (t : ℝ) (n : ℕ) (x : ℝ) :=
  (2*step n)⁻¹*(|x-t|-|x-(t+step n)|+step n)

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem ramp_range (t : ℝ) (n : ℕ) (x : ℝ) : ‖ramp t n x‖ ≤ 1 := by
  have h := step_pos n
  have k := abs_abs_sub_abs_le_abs_sub (x-t) (x-(t+step n))
  rw [show (x-t)-(x-(t+step n)) = step n by ring,abs_of_pos h] at k
  rw [ramp,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < (2*step n)⁻¹),
      inv_mul_le_iff₀ (by positivity)]
  obtain ⟨l,u⟩ := abs_le.mp k
  rw [abs_le]
  constructor <;> linarith

theorem ramp_limit (t x : ℝ) :
    Tendsto (fun n => ramp t n x) atTop (𝓝 ((Ioi t).indicator (1 : ℝ → ℝ) x)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases tx : t < x
  · have hs : Tendsto step atTop (𝓝 0) := by
      exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_mono (f := Nat.cast) (fun _ => le_add_of_nonneg_right zero_le_one)
          tendsto_natCast_atTop_atTop)
    filter_upwards [hs.eventually (gt_mem_nhds (sub_pos.mpr tx))] with n hn
    have h := step_pos n
    rw [Set.indicator_of_mem (show x ∈ Ioi t from tx),Pi.one_apply,ramp,
      abs_of_pos (sub_pos.mpr tx),abs_of_pos (show 0 < x-(t+step n) by linarith),
      show x-t-(x-(t+step n))+step n = 2*step n by ring,inv_mul_cancel₀ (by positivity)]
  filter_upwards with n
  have h := step_pos n
  rw [Set.indicator_of_notMem (show x ∉ Ioi t from tx),ramp,
      abs_of_nonpos (show x-t ≤ 0 by linarith),
      abs_of_nonpos (show x-(t+step n) ≤ 0 by linarith)]
  ring

theorem tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    Tendsto (fun n => ∫ x, ramp t n x ∂μ) atTop (𝓝 (μ.real (Ioi t))) := by
  rw [← integral_indicator_one measurableSet_Ioi]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
  · intro n
    exact (show Continuous (ramp t n) by unfold ramp; fun_prop).aestronglyMeasurable
  · exact fun n => Eventually.of_forall (ramp_range t n)
  exact Eventually.of_forall (ramp_limit t)

end
end V88.Gap
