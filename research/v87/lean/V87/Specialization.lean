import V87.Midpoint
import Lib.CatZero.Basic

/-!
Generic points use the CatZeroCone interface of abc-lean. Their images
are rays in an OpenAI CAT.Space. Normalization and contraction are
assumptions on the specialization, separate from the height comparison.
The Busemann functions are allowed to be asymmetric in the rays.
-/

open CatZeroCone
open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped NNReal RealInnerProductSpace unitInterval

namespace V87

variable {X P : Type*} [CatZeroCone X] [MetricSpace P]

/-- Every ray has the generic speed, and all cross-time distances
are bounded by their counterparts on the generic cone. -/
structure Specializes (r : X → Ray P) : Prop where
  speed : ∀ x, (r x).speed = ‖x‖
  short : ∀ x y s t, dist (r x s) (r y t) ≤ dist (s • x) (t • y)

namespace Specializes

variable {r : X → Ray P} (hr : Specializes r)
include hr

theorem origin (x y : X) : r x 0 = r y 0 :=
  dist_le_zero.mp (by simpa using hr.short x y 0 0)

theorem sameTime (x y : X) (s : ℝ≥0) : dist (r x s) (r y s) ≤ (s : ℝ) * dist x y :=
  (hr.short x y s s).trans_eq (CatZeroCone.dist_smul_smul ..)

omit hr in
private theorem half_bound (x y : X) (s : ℝ≥0) :
    dist (s • (x ∔ y)) ((2 * s) • x) ≤ (s : ℝ) * dist x y := by
  have two : (2 : ℝ≥0) • x = x ∔ x := by
    simpa [one_add_one_eq_two] using (smul_coneAdd_smul 1 1 x).symm
  rw [mul_comm, mul_smul, CatZeroCone.dist_smul_smul, two, coneAdd_comm x y, dist_comm x y]
  exact mul_le_mul_of_nonneg_left (dist_coneAdd_right_le ..) s.coe_nonneg

private theorem chord_of_exact [Space P] {x y : X} (s : ℝ≥0)
    (exact : dist (r x (2 * s)) (r y (2 * s)) = ((2 * s : ℝ≥0) : ℝ) * dist x y) :
    r (x ∔ y) s = chord (r x (2 * s)) (r y (2 * s)) halfTime := by
  apply eq_chord
  · rw [exact, NNReal.coe_mul, NNReal.coe_two, show (halfTime : ℝ) = 1 / 2 from rfl]
    refine (hr.short _ _ _ _).trans ((half_bound x y s).trans_eq ?_)
    ring
  · rw [exact, NNReal.coe_mul, NNReal.coe_two, show (halfTime : ℝ) = 1 / 2 from rfl,
      coneAdd_comm x y]
    refine (hr.short _ _ _ _).trans ((half_bound y x s).trans_eq ?_)
    rw [dist_comm y x]
    ring

private theorem cone_formula (x y : X) (s : ℝ≥0) :
    ((s : ℝ) * (r (x ∔ y)).speed) ^ 2 =
      2 * (((s : ℝ) * (r x).speed) ^ 2 + ((s : ℝ) * (r y).speed) ^ 2) -
        ((s : ℝ) * dist x y) ^ 2 := by
  simp only [hr.speed, mul_pow, norm_coneAdd_sq, dist_sq_eq]
  ring

/-- At every time the pair keeps its distance iff the Busemann cost
is subadditive at this pair for every local reference point. In the
height application the latter inequality follows when both heights vanish. -/
theorem exact_iff_bus [Space P] (x y : X) :
    (∀ s : ℝ≥0, dist (r x s) (r y s) = (s : ℝ) * dist x y) ↔
      (∀ z, (r (x ∔ y)).bus z ≤ (r x).bus z + (r y).bus z) := by
  constructor
  · intro equality z
    apply sub_nonpos.mp
    suffices (r (x ∔ y)).bus z - ((r x).bus z + (r y).bus z) ≤
        0 * dist z (r (x ∔ y) 0) by simpa using this
    refine Real.le_mul_of_forall_two_mul_le_sq_add_sq le_rfl dist_nonneg fun s => ?_
    have hi := cn (r x (2 * s)) (r y (2 * s)) halfTime z
    rw [← hr.chord_of_exact s (equality _), equality, show (halfTime : ℝ) = 1 / 2 from rfl] at hi
    have ax := (r x).dist_sq_upper z (2 * s)
    have byy := (r y).dist_sq_upper z (2 * s)
    rw [hr.origin x (x ∔ y)] at ax
    rw [hr.origin y (x ∔ y)] at byy
    simp only [NNReal.coe_mul, NNReal.coe_two] at hi ax byy
    linarith only [hi, ax, byy, (r (x ∔ y)).dist_sq_lower z s, hr.cone_formula x y s]
  · intro h s
    have short := (hr.cone_formula x y s).trans_le
      (sub_le_sub_left (pow_le_pow_left₀ dist_nonneg (hr.sameTime x y s) 2) _)
    obtain ⟨z, law⟩ := midpoint_witness _ _ _ s (hr.origin x (x ∔ y)) (hr.origin y (x ∔ y)) short
    have zero := law.trans (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) s.coe_nonneg) (by linarith only [h z]))
    have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm zero (sq_nonneg _)))
    have eq2 := congrArg (· ^ 2) eq
    rw [sumLength, Real.sq_sqrt ((sq_nonneg _).trans short), hr.cone_formula] at eq2
    exact le_antisymm (hr.sameTime x y s) (le_of_sq_le_sq (by linarith only [eq2]) dist_nonneg)

/-- The negative Busemann value dominates the generic pairing. -/
theorem bus_le (x y : X) (t : ℝ≥0) :
    (r y).bus (r x t) ≤ -(t : ℝ) * ⟪y, x⟫ := by
  suffices (r y).bus (r x t) + (t : ℝ) * ⟪y, x⟫ ≤ 0 * ((t : ℝ) * ‖x‖) by linarith
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq le_rfl
    (mul_nonneg t.coe_nonneg (CatZeroCone.norm_nonneg _)) fun s => ?_
  have h := ((r y).dist_sq_lower (r x t) s).trans
    (pow_le_pow_left₀ dist_nonneg (hr.short x y t s) 2)
  rw [hr.speed, dist_sq_eq, inner_smul_smul, CatZeroCone.norm_smul,
    CatZeroCone.norm_smul, inner_comm x y] at h
  linarith only [h]

end Specializes
end V87
