import V87.RayPairing

open CatZeroCone Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped NNReal RealInnerProductSpace

namespace V87

noncomputable section

universe u
variable {X : Type u} {P : Type*} [CatZeroCone X] [MetricSpace P]
  {B : BusemannPairing X 1} {r : X → X → ℝ}

/-- Saturation on each half-line follows already from the charge axioms. -/
theorem ray_pair (B : BusemannPairing X 1) (x : X) (s : ℝ≥0) :
    B.pair x (s • x) = (s : ℝ) * ‖x‖^2 := by
  have a := B.inner_le x (s • x)
  rw [CatZeroCone.inner_smul_right, inner_self, one_mul] at a
  refine le_antisymm ?_ a
  have upper := (le_abs_self _).trans (B.abs_pair_le x (s • x))
  rw [CatZeroCone.norm_smul] at upper
  linarith only [upper]

namespace Compatible

variable (h : Compatible B r)
include h

theorem along (x : X) (s t : ℝ≥0) :
    r (s • x) (t • x) = dist s t * ‖x‖ := by
  rw [(h.exact (s • x) (t • x)).2 (by rw [B.smul_left, ray_pair, inner_smul_smul,
        inner_self, mul_assoc])]
  have hx := CatZeroCone.norm_nonneg x
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), NNReal.dist_eq, dist_sq_eq, inner_smul_smul,
      inner_self, CatZeroCone.norm_smul, CatZeroCone.norm_smul, mul_pow |(s : ℝ) - t|, sq_abs]
  ring

variable {q : X → P} (d : ∀ x y, dist (q x) (q y) = r x y)
include d

/-- Turn any metric realization of a compatible distance into OpenAI rays. -/
def ray (x : X) : Ray P where
  path t := q (t • x)
  speed := ‖x‖
  dist_eq s t := by rw [d, h.along]

theorem specializes : Specializes (h.ray d) where
  speed _ := rfl
  short x y s t := by
    change dist (q _) (q _) ≤ _
    rw [d]
    exact h.le ..

/-- The signed Busemann function exactly recovers the original pairing.
No assumption of nonpositive curvature is needed for this implication. -/
theorem represents (x y : X) : -(h.ray d x).bus (q y) = B.pair x y := by
  let a := h.ray d x
  have s (t : ℝ≥0) : dist (q y) (a t) = r (t • x) y :=
    (dist_comm _ _).trans (d _ _)
  have sp : a.speed = ‖x‖ := rfl
  apply neg_eq_iff_eq_neg.mpr
  apply le_antisymm
  · apply sub_nonpos.mp
    suffices a.bus (q y) - -B.pair x y ≤ 0 * ‖y‖ by simpa using this
    refine Real.le_mul_of_forall_two_mul_le_sq_add_sq le_rfl (CatZeroCone.norm_nonneg _) ?_
    intro t
    have low := a.dist_sq_lower (q y) t
    rw [s t, sp] at low
    have up := h.upper (t • x) y
    rw [CatZeroCone.norm_smul, B.smul_left] at up
    linarith only [low, up]
  · apply ge_of_tendsto' (a.tendsto_bus (q y))
    intro t
    have test := h.four x 0 (t • x) y
    rw [ray_pair, B.zero_left, B.zero_left, ← norm_def] at test
    rw [sp, s t]
    linarith only [test]

theorem represents_at_one (x y : X) :
    -(h.ray d x).bus (h.ray d y 1) = B.pair x y := by
  rw [show h.ray d y 1 = q y by change q ((1 : ℝ≥0) • y) = q y; rw [one_smul]]
  exact h.represents d x y

end Compatible

/-- Give a name to the pseudometric so that the original cone metric
on X stays unchanged. -/
def Copy {X : Type*} (_r : X → X → ℝ) := X

@[instance_reducible] def Compatible.pseudo (h : Compatible B r) : PseudoMetricSpace (Copy r) where
  dist := r
  dist_self x := le_antisymm ((h.le _ _).trans_eq (dist_self _)) (h.nonneg ..)
  dist_comm := h.symm
  dist_triangle := h.triangle

/-- Every arithmetic pairing has a metric ray representation. The
canonical distance is minimal. The target need not be CAT(0). -/
theorem representation (B : BusemannPairing X 1) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (a : X → Ray Y), Specializes a ∧
    (∀ x y, dist (a x 1) (a y 1) = observed B x y) ∧
    (∀ x y, -(a x).bus (a y 1) = B.pair x y) := by
  let h := compatible_observed B
  let := h.pseudo
  let Y := SeparationQuotient (Copy (observed B))
  let q : X → Y := fun x => SeparationQuotient.mk (X := Copy (observed B)) x
  have d (x y : X) : dist (q x) (q y) = observed B x y := rfl
  refine ⟨Y, inferInstance, h.ray d, h.specializes d, ?_, h.represents_at_one d⟩
  intro x y
  change dist (q ((1 : ℝ≥0) • x)) (q ((1 : ℝ≥0) • y)) = _
  rw [one_smul, one_smul, d]

end
end V87
