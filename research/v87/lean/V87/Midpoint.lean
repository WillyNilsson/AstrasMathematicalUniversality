import Mathlib.Analysis.Real.Sqrt
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Rays

/-!
A quantitative test of local contraction using the scaled Busemann
functions in OpenAI's CAT(0) library. The local rays a, b and c model
the specializations of x, y and twice their generic midpoint. The
hypotheses record radial normalization, contraction and a bound for
the augmented height at arbitrary local references. No identification
of these references with ordinary residue-field reductions is assumed.
-/

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped NNReal unitInterval

namespace V87

variable {P : Type*} [MetricSpace P] [Space P]

/-- With Euclidean rays this would be the norm of the sum of their
positions at time s. In general only distances enter the formula. -/
noncomputable def sumLength (a b : Ray P) (s : ℝ≥0) : ℝ :=
  √(2 * (((s : ℝ) * a.speed) ^ 2 + ((s : ℝ) * b.speed) ^ 2) - dist (a s) (b s) ^ 2)

private theorem fraction {r n : ℝ} (hn : 0 ≤ n) (le : n ≤ r) :
    ∃ t : I, ∀ m : ℝ,
      (r - n) ^ 2 ≤ (t : ℝ) * (r ^ 2 + 4 * (1 - (t : ℝ)) * m ^ 2 - 4 * n * m) := by
  obtain ⟨t, ht⟩ : ∃ t : I, n = (1 - (t : ℝ)) * r := by
    rcases (hn.trans le).eq_or_lt with h | h
    · exact ⟨0, by simp; linarith⟩
    · refine ⟨⟨(r - n) / r, unitInterval.div_mem (sub_nonneg.mpr le) h.le
        (sub_le_self r hn)⟩, ?_⟩
      change n = (1 - (r - n) / r) * r
      rw [sub_mul, one_mul, div_mul_cancel₀ _ h.ne']
      ring
  refine ⟨t, fun m => ?_⟩
  rw [ht]
  have positive := mul_nonneg (unitInterval.nonneg t)
    (mul_nonneg (sub_nonneg.mpr t.2.2) (sq_nonneg (2 * m - r)))
  linarith only [positive]

/-- A reference on the segment from the origin to the local midpoint
detects the discrepancy from the prescribed generic length s * c.speed.
The sign uses charge = -bus. The third ray need not pass through the
local midpoint. -/
theorem midpoint_witness (a b c : Ray P) (s : ℝ≥0)
    (ha : a 0 = c 0) (hb : b 0 = c 0)
    (short : ((s : ℝ) * c.speed) ^ 2 ≤
      2 * (((s : ℝ) * a.speed) ^ 2 + ((s : ℝ) * b.speed) ^ 2) - dist (a s) (b s) ^ 2) :
    ∃ z : P, (sumLength a b s - (s : ℝ) * c.speed) ^ 2 ≤
      4 * (s : ℝ) * (c.bus z - a.bus z - b.bus z) := by
  have sq : (sumLength a b s) ^ 2 =
      2 * (((s : ℝ) * a.speed) ^ 2 + ((s : ℝ) * b.speed) ^ 2) - dist (a s) (b s) ^ 2 :=
    Real.sq_sqrt ((sq_nonneg _).trans short)
  obtain ⟨t, estimate⟩ := fraction (mul_nonneg s.coe_nonneg c.speed_nonneg)
    (le_of_sq_le_sq (short.trans_eq sq.symm) (Real.sqrt_nonneg _))
  let m := chord (a s) (b s) halfTime
  let z := chord (c 0) m t
  refine ⟨z, (estimate (dist (c 0) m)).trans ?_⟩
  rw [sq]
  have da : dist (a s) (c 0) = (s : ℝ) * a.speed := by rw [← ha, dist_comm, a.dist_zero]
  have db : dist (b s) (c 0) = (s : ℝ) * b.speed := by rw [← hb, dist_comm, b.dist_zero]
  have ma : dist (a s) m = 1 / 2 * dist (a s) (b s) := by
    rw [dist_comm, dist_chord_left]; rfl
  have mb : dist (b s) m = 1 / 2 * dist (a s) (b s) := by
    rw [dist_comm, dist_chord_right, show (halfTime : ℝ) = 1 / 2 from rfl]
    ring
  have ac := cn (c 0) m t (a s)
  have bc := cn (c 0) m t (b s)
  rw [da, ma, dist_comm (a s) z] at ac
  rw [db, mb, dist_comm (b s) z] at bc
  have cc := c.bus_sub_le (c 0) z
  rw [c.bus_ray, NNReal.coe_zero, neg_zero, zero_mul, dist_comm, dist_chord_left] at cc
  linear_combination 2 * a.dist_sq_lower z s + 2 * b.dist_sq_lower z s +
    2 * ac + 2 * bc + 4 * (s : ℝ) * cc

/-- At each place allow a different space, weight and positive time.
For the geometric application the bound H is h(x) + h(y) - h(x ∔ y).
The hypothesis on all local references is essential to this proof. -/
theorem midpoint_sum {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, MetricSpace (M i)] [∀ i, Space (M i)] (a b c : ∀ i, Ray (M i))
    (s : ι → ℝ≥0) (w : ι → ℝ) (pos : ∀ i, 0 < (s i : ℝ)) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, a i 0 = c i 0) (hb : ∀ i, b i 0 = c i 0)
    (short : ∀ i, ((s i : ℝ) * (c i).speed) ^ 2 ≤
      2 * (((s i : ℝ) * (a i).speed) ^ 2 + ((s i : ℝ) * (b i).speed) ^ 2) -
        dist (a i (s i)) (b i (s i)) ^ 2)
    {H : ℝ} (bound : ∀ z : ∀ i, M i,
      ∑ i, w i * ((c i).bus (z i) - (a i).bus (z i) - (b i).bus (z i)) ≤ H) :
    ∑ i, w i * ((sumLength (a i) (b i) (s i) - (s i : ℝ) * (c i).speed) ^ 2 / (s i : ℝ)) ≤
      4 * H := by
  choose z witness using fun i => midpoint_witness (a i) (b i) (c i) (s i) (ha i) (hb i) (short i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bound z) (by norm_num : (0 : ℝ) ≤ 4))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm 4]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (pos i)).2 ?_) (hw i)
  linarith only [witness i]

end V87
