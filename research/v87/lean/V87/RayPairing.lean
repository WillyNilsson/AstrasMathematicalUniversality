import V87.Specialization
import V87.Secant

open CatZeroCone Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped NNReal RealInnerProductSpace

namespace V87.Specializes

variable {X P : Type*} [CatZeroCone X] [MetricSpace P]
  {r : X → Ray P} (hr : Specializes r)

include hr

theorem ray_smul (t : ℝ≥0) (x : X) (s : ℝ≥0) : r (t • x) s = r x (s * t) := by
  apply dist_le_zero.mp
  exact (hr.short (t • x) x s (s * t)).trans_eq (by rw [smul_smul, dist_self])

theorem bus_smul (t : ℝ≥0) (x : X) (z : P) :
    (r (t • x)).bus z = (t : ℝ) * (r x).bus z := by
  apply tendsto_nhds_unique ((r (t • x)).tendsto_bus z)
  rcases t.coe_nonneg.eq_or_lt with h | h
  · convert (tendsto_const_nhds (x := (t : ℝ) * (r x).bus z) (f := atTop (α := ℝ≥0))) using 1
    ext s
    rw [hr.speed, CatZeroCone.norm_smul, ← h, zero_mul, zero_mul, zero_mul]
  · have ht : 0 < t := h
    have top : Tendsto (fun s : ℝ≥0 => s * t) atTop atTop :=
      tendsto_id.atTop_mul_const ht
    refine ((((r x).tendsto_bus z).comp top).const_mul (t : ℝ)).congr ?_
    intro s
    simp only [Function.comp_apply, hr.ray_smul, hr.speed, CatZeroCone.norm_smul, NNReal.coe_mul]
    ring

variable [Space P]

/-- Joint variation in direction and reference. The second distance
is the smaller local distance, even if the references are atypical. -/
theorem bus_four (a b : X) (z w : P) :
    -(r a).bus z - (-(r b).bus z) - (-(r a).bus w - (-(r b).bus w)) ≤
      dist a b * dist z w := by
  have left := ((r a).tendsto_sq z).neg.sub ((r b).tendsto_sq z).neg
  have right := ((r a).tendsto_sq w).neg.sub ((r b).tendsto_sq w).neg
  refine le_of_tendsto (left.sub right) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have pos : 0 < (t : ℝ) := ht
  have c := (cross_le z w (r a t) (r b t)).trans
    (mul_le_mul_of_nonneg_left (hr.sameTime a b t) dist_nonneg)
  field_simp
  unfold cross at c
  linarith only [c]

theorem bus_upper (x y : X) :
    dist (r x 1) (r y 1) ^ 2 ≤ ‖x‖^2 + ‖y‖^2 - 2 * (-(r x).bus (r y 1)) := by
  have h := (r x).dist_sq_upper (r y 1) 1
  rw [hr.origin x y, dist_comm (r y 1) (r y 0), Ray.dist_zero, hr.speed, hr.speed,
    NNReal.coe_one, dist_comm (r y 1)] at h
  linarith only [h]

/-- The arithmetic pairing interface in abc-lean, constructed from
OpenAI CAT rays. Both sign and direction of the arguments matter. -/
noncomputable def pairing : BusemannPairing X 1 where
  pair x y := -(r x).bus (r y 1)
  weight_nonneg := zero_le_one
  inner_le x y := by simpa [inner_comm x y] using neg_le_neg (hr.bus_le y x 1)
  smul_left t x y := by rw [hr.bus_smul, mul_neg]
  four_points a b x y := by
    linarith only [hr.bus_four a b (r x 1) (r y 1), hr.bus_upper x y,
      sq_nonneg (dist a b - dist (r x 1) (r y 1))]

theorem compatible : Compatible hr.pairing (fun x y => dist (r x 1) (r y 1)) where
  nonneg _ _ := dist_nonneg
  symm _ _ := dist_comm ..
  triangle _ _ _ := dist_triangle ..
  upper x y := hr.bus_upper x y
  four a b x y := hr.bus_four a b (r x 1) (r y 1)

/-- The gap in one orientation controls distance loss in either order. -/
theorem distance_cost (x y : X) :
    let D := dist x y ^ 2 - dist (r x 1) (r y 1) ^ 2
    let E := -(r y).bus (r x 1) - ⟪y, x⟫
    2 * E ≤ D ∧ (dist x y - dist (r x 1) (r y 1)) ^ 2 ≤ 2 * E := by
  have cmp := hr.compatible.squeeze y x
  dsimp only [pairing] at cmp
  rw [dist_comm y x, dist_comm (r y 1)] at cmp
  exact cmp.symm

end V87.Specializes
