import OAI.NumberTheory.Transcendence.Schanuel.CAT.Rays
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
One-dimensional tests in a CAT(0) space. The statement concerns the
entire directed Busemann profiles, even when they are asymmetric.
-/

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open Filter Topology
open scoped NNReal

namespace V87

variable {P : Type*} [MetricSpace P] [Space P] [CompleteSpace P]

namespace Profiles

noncomputable section

/-- At unit speed, s minus the Busemann function of b evaluated at a(s). -/
def f (a b : Ray P) (s : ℝ) : ℝ := s - b.bus (a s.toNNReal)

omit [Space P] [CompleteSpace P] in
theorem evaluate (a b : Ray P) (s : ℝ≥0) : f a b s = (s : ℝ) - b.bus (a s) := by
  simp [f]

omit [Space P] [CompleteSpace P] in
theorem continuous (a b : Ray P) : Continuous (f a b) := by
  have hc : Continuous a.path := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨a.speed, a.speed_nonneg⟩) ?_).continuous
    intro x y
    rw [a.dist_eq, mul_comm]
    exact le_rfl
  exact continuous_id.sub (b.continuous_bus.comp (hc.comp continuous_real_toNNReal))

omit [Space P] [CompleteSpace P] in
theorem regular {a b : Ray P} (ha : a.speed = 1) (hb : b.speed = 1) {s t : ℝ≥0}
    (st : s ≤ t) : f a b s ≤ f a b t ∧ f a b t - f a b s ≤ 2 * ((t : ℝ) - s) := by
  have l := b.bus_sub_le (a t) (a s)
  have u := b.bus_sub_le (a s) (a t)
  rw [hb, a.dist_eq, ha, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from st))] at l
  rw [hb, dist_comm, a.dist_eq, ha, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr
    (show (s : ℝ) ≤ t from st))] at u
  rw [evaluate, evaluate]
  constructor <;> linarith

omit [Space P] [CompleteSpace P] in
theorem lower (a b : Ray P) (hb : b.speed = 1) (s t : ℝ≥0) :
    (s : ℝ) + t - f a b s ≤ dist (a s) (b t) := by
  have h := b.bus_le (a s) t
  rw [hb] at h
  rw [evaluate]
  linarith

private theorem along (a b : Ray P) (hb : b.speed = 1) (r : ℝ≥0) {s t : ℝ≥0}
    (st : s ≤ t) :
    dist (a r) (b t)^2 ≤ dist (a r) (b s)^2 + (t : ℝ)^2 - (s : ℝ)^2 +
      2 * ((t : ℝ) - s) * ((r : ℝ) - f a b r) := by
  have step : b t = b.flow (t - s) (b s) := by
    apply b.eq_flow
    · rw [Ray.dist_eq, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr
        (show (s : ℝ) ≤ t from st)), neg_sub, NNReal.coe_sub st]
    · rw [Ray.bus_ray, Ray.bus_ray, NNReal.coe_sub st]
      exact le_of_eq (by ring)
  have h := b.evi (t - s) (b s) (a r)
  rw [← step, b.bus_ray, hb, NNReal.coe_sub st, dist_comm (b s), dist_comm (b t)] at h
  rw [evaluate]
  linarith only [h]

omit [Space P] [CompleteSpace P] in
private theorem integral_upper {a b : Ray P} (ha : a.speed = 1) (hb : b.speed = 1)
    {s t : ℝ≥0} (st : s ≤ t) :
    (∫ u in (s : ℝ)..(t : ℝ), f a b u) ≤ ((t : ℝ) - s) * f a b t := by
  have h : (∫ u in (s : ℝ)..(t : ℝ), f a b u) ≤
      ∫ _ in (s : ℝ)..(t : ℝ), f a b t := by
    refine intervalIntegral.integral_mono_on st ((continuous ..).intervalIntegrable ..)
      intervalIntegrable_const fun u hu => ?_
    have h₀ : 0 ≤ u := s.coe_nonneg.trans hu.1
    exact (regular ha hb (s := ⟨u,h₀⟩) (t := t) hu.2).1
  rwa [intervalIntegral.integral_const, smul_eq_mul] at h

def potential (a b : Ray P) (s : ℝ≥0) :=
  dist (a s) (b s)^2 - 4 * (s : ℝ)^2 +
    2 * ((∫ u in (0 : ℝ)..(s : ℝ), f a b u) + (∫ u in (0 : ℝ)..(s : ℝ), f b a u))

private theorem step {a b : Ray P} (ha : a.speed = 1) (hb : b.speed = 1)
    {s t : ℝ≥0} (st : s ≤ t) :
    potential a b t - potential a b s ≤ 4 * ((t : ℝ) - s)^2 := by
  have endp := along b a ha t st
  rw [dist_comm (b t) (a t), dist_comm (b t) (a s)] at endp
  have l (p q : Ray P) := intervalIntegral.integral_add_adjacent_intervals
    (a := 0) (b := (s : ℝ)) (c := (t : ℝ)) (μ := MeasureTheory.volume)
    ((continuous p q).intervalIntegrable ..) ((continuous p q).intervalIntegrable ..)
  unfold potential
  linarith only [l a b, l b a, along a b hb s st, endp, integral_upper ha hb st,
    integral_upper hb ha st, mul_le_mul_of_nonneg_left (regular ha hb st).2
    (sub_nonneg.mpr (show (s : ℝ) ≤ t from st))]

private theorem subdivide (g : ℝ≥0 → ℝ)
    (h : ∀ s t : ℝ≥0, s ≤ t → g t - g s ≤ 4 * ((t : ℝ) - s)^2)
    (n : ℕ) {s t : ℝ≥0} (st : s ≤ t) :
    g t - g s ≤ (1/2 : ℝ)^n * (4 * ((t : ℝ) - s)^2) := by
  induction n generalizing s t with
  | zero => simpa only [pow_zero, one_mul] using h s t st
  | succ n ih =>
    let m : ℝ≥0 := (s + t) / 2
    have mid : (m : ℝ) = ((s : ℝ) + t) / 2 := by simp [m]
    have le : (s : ℝ) ≤ t := st
    have a := ih (s := s) (t := m) (show (s : ℝ) ≤ m by linarith)
    have b := ih (s := m) (t := t) (show (m : ℝ) ≤ t by linarith)
    rw [mid] at a b
    rw [pow_succ]
    linarith only [a, b]

/-- Every diagonal increment is controlled. An ordinary integral is
enough, including when a profile has corners. -/
theorem monotone {a b : Ray P} (ha : a.speed = 1) (hb : b.speed = 1) :
    Antitone (potential a b) := by
  intro s t st
  have limit := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_const (4 * ((t : ℝ) - s)^2)
  rw [zero_mul] at limit
  exact sub_nonpos.mp (ge_of_tendsto' limit fun n =>
    subdivide (potential a b) (fun _ _ => step ha hb) n st)

/-- Integrate along the diagonal first, then finish along the longer
ray. In the symmetric case the mixture of branching times attains
this upper bound simultaneously for every pair of times. -/
theorem upper {a b : Ray P} (ha : a.speed = 1) (hb : b.speed = 1)
    (o : a 0 = b 0) {s t : ℝ≥0} (st : s ≤ t) :
    dist (a s) (b t)^2 ≤ ((s : ℝ) + t)^2 - 2 *
      (((t : ℝ) - s) * f a b s + (∫ u in (0 : ℝ)..(s : ℝ), f a b u) +
        (∫ u in (0 : ℝ)..(s : ℝ), f b a u)) := by
  have test := monotone ha hb (show (0 : ℝ≥0) ≤ s from bot_le)
  unfold potential at test
  simp only [o, dist_self, NNReal.coe_zero, intervalIntegral.integral_same] at test
  linarith only [test, along a b hb s st]

/-- The extra squared distance above the lower bound is controlled by
a term depending only on the common profile. -/
theorem width {a b : Ray P} (ha : a.speed = 1) (hb : b.speed = 1)
    (o : a 0 = b 0) (sym : f a b = f b a) {s t : ℝ≥0} (st : s ≤ t) :
    dist (a s) (b t)^2 - ((s : ℝ) + t - f a b s)^2 ≤
      4 * ((s : ℝ) * f a b s - (∫ u in (0 : ℝ)..(s : ℝ), f a b u)) - f a b s ^ 2 := by
  have h := upper ha hb o st
  rw [← sym] at h
  linarith only [h]

end
end Profiles
end V87
