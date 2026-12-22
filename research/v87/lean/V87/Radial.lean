import V87.Arena
import V87.Return

/-! A uniform estimate on equal-time distances bounds the Busemann pairing.
The second ray moves to infinity while the first is evaluated at time one.
There is no assumption of a flat sector. -/

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped NNReal unitInterval

namespace V87

variable {P : Type*} [MetricSpace P] [Space P] (r s : Ray P)

private theorem move_back {t : ℝ≥0} (ht : 1 ≤ (t : ℝ)) :
    r 1 = chord (r 0) (r t) ⟨1 / (t : ℝ), unitInterval.div_mem zero_le_one t.2 ht⟩ := by
  have pos : 0 < (t : ℝ) := by linarith
  apply eq_chord
  · rw [dist_comm, r.dist_zero, r.dist_zero, NNReal.coe_one]
    dsimp only
    exact le_of_eq (by field_simp)
  · rw [r.dist_eq, NNReal.dist_eq, NNReal.coe_one, abs_of_nonpos (by linarith), r.dist_zero]
    dsimp only
    exact le_of_eq (by field_simp; ring)

/-- Upper bound on the Busemann pairing from a bound on all equal times.
The multiplier a may be zero, so degenerate intervals need no special case. -/
theorem radial (origin : r 0 = s 0) {a b : ℝ} (ha : 0 ≤ a)
    (bound : ∀ t : ℝ≥0, a * dist (r t) (s t) ^ 2 ≤ (t : ℝ) ^ 2 * b) :
    a * (r.speed ^ 2 + s.speed ^ 2 + 2 * s.bus (r 1)) ≤ b := by
  by_contra! h
  let c := a * (r.speed ^ 2 + s.speed ^ 2 + 2 * s.bus (r 1)) - b
  have hc : 0 < c := sub_pos.mpr h
  let t : ℝ≥0 := ⟨1 + a * r.speed ^ 2 / c, by positivity⟩
  have ht : 1 ≤ (t : ℝ) := by
    change 1 ≤ 1 + a * r.speed ^ 2 / c
    exact le_add_of_nonneg_right (by positivity)
  have strict : a * r.speed ^ 2 < (t : ℝ) * c := by
    change _ < (1 + a * r.speed ^ 2 / c) * c
    rw [add_mul, one_mul, div_mul_cancel₀ _ hc.ne']
    linarith
  have pt : 0 < (t : ℝ) := by linarith
  have le := cn (r 0) (r t) ⟨1 / (t : ℝ), unitInterval.div_mem zero_le_one t.2 ht⟩ (s t)
  rw [← move_back r ht, dist_comm (s t) (r 1), dist_comm (s t) (r 0),
    dist_comm (s t) (r t), r.dist_zero, origin, s.dist_zero] at le
  have cmp := mul_le_mul_of_nonneg_left ((s.dist_sq_lower (r 1) t).trans le) ha
  dsimp only at cmp
  field_simp at cmp
  unfold c at strict
  have bad := mul_lt_mul_of_pos_left strict pt
  linarith only [cmp, bound t, bad]

end V87
