import V87.Recovery

/-!
Only the directed charges, including the values on the diagonal, are
needed to read off the large-depth distance. The observable below uses
no metric in its definition and no symmetry in the pairing.
-/

open CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace V87
noncomputable section

variable {X : Type*} [CatZeroCone X]

/-- The nonnegative square root of twice the directed defect. -/
def scalar (B : BusemannPairing X 1) (x y : X) :=
  Real.sqrt (B.pair x x + B.pair y y - 2 * B.pair x y)

theorem scalar_sq (B : BusemannPairing X 1) (x y : X) :
    scalar B x y ^ 2 = ‖x‖^2 + ‖y‖^2 - 2 * B.pair x y := by
  rw [scalar, B.pair_self, B.pair_self, one_mul, one_mul,
    Real.sq_sqrt (by linarith only [B.pair_le_mul_sq_add_sq x y])]

theorem Compatible.scalar_bounds {B : BusemannPairing X 1} {r : X → X → ℝ}
    (h : Compatible B r) (x y : X) :
    r x y ≤ scalar B x y ∧ scalar B x y ≤ dist x y := by
  constructor
  · apply le_of_sq_le_sq _ (show 0 ≤ scalar B x y from Real.sqrt_nonneg _)
    rw [scalar_sq]
    exact h.upper x y
  · apply le_of_sq_le_sq _ dist_nonneg
    rw [scalar_sq, dist_sq_eq]
    linarith only [B.inner_le x y]

/-- Exactly zero endpoint sum is equivalent to exact agreement of
every compatible distance. An upper bound holds in the reverse direction. -/
theorem Compatible.endpoints {B : BusemannPairing X 1} {r : X → X → ℝ}
    (h : Compatible B r) (x y : X) :
    (dist x y - r x y)^2 / 2 ≤ gain B x y x + gain B x y y ∧
    gain B x y x + gain B x y y ≤ dist x y ^ 2 - r x y ^ 2 := by
  refine ⟨by linarith only [h.loss x y], ?_⟩
  have a := B.inner_le (x ∔ y) x
  have b := B.inner_le (x ∔ y) y
  rw [inner_comm, inner_self_coneAdd] at a
  rw [inner_comm, coneAdd_comm x y, inner_self_coneAdd, inner_comm y x, coneAdd_comm y x] at b
  have u := h.upper y x
  rw [h.symm y x] at u
  rw [gain, gain, B.pair_self, B.pair_self]
  linarith only [dist_sq_eq x y, h.upper x y, u, a, b]

theorem Compatible.test {B : BusemannPairing X 1} {r : X → X → ℝ}
    (h : Compatible B r) (x y : X) :
    gain B x y x + gain B x y y = 0 ↔ r x y = dist x y := by
  obtain ⟨l,u⟩ := h.endpoints x y
  constructor
  · intro test
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith only [test, l]) (sq_nonneg _)))).symm
  · intro eq
    rw [eq] at l u
    linarith only [l, u, sq_nonneg (dist x y - dist x y)]

end
end V87

open CatZeroCone Filter Topology NumberField IsDedekindDomain FiltrationCone Finset
open scoped NNReal RealInnerProductSpace

namespace V87
noncomputable section

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L}
  {x y : X} {A B C : ℝ}

variable (P : HeightOneSpectrum (𝓞 L))

theorem recover_scalar (hx : x ∈ closure (finiteLocus X))
    (hy : y ∈ closure (finiteLocus X)) :
    Tendsto (fun s : ℝ≥0 => scalar P.pairing (s • x) (s • y) / (s : ℝ))
      atTop (𝓝 (dist x y)) := by
  refine (recover_rees P hx hy).squeeze' tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with s h
  · exact div_le_div_of_nonneg_right
      (((compatible_rees P).scalar_bounds (s • x) (s • y)).1) s.coe_nonneg
  · rw [div_le_iff₀' (NNReal.coe_pos.mpr h), ← dist_smul_smul]
    exact ((compatible_rees P).scalar_bounds (s • x) (s • y)).2

/-- At one fixed prime the cross charge divided by depth recovers the
generic inner product. The directions can be arbitrary limit points
of the finite-height locus. -/
theorem recover_inner (hx : x ∈ closure (finiteLocus X))
    (hy : y ∈ closure (finiteLocus X)) :
    Tendsto (fun s : ℝ≥0 => P.pairing.pair x (s • y) / (s : ℝ))
      atTop (𝓝 ⟪x,y⟫) := by
  have l := ((tendsto_const_nhds (x := ‖x‖^2 + ‖y‖^2)).sub
    ((recover_scalar P hx hy).pow 2)).div_const 2
  rw [show (‖x‖^2 + ‖y‖^2 - dist x y ^ 2) / 2 = ⟪x,y⟫ by rw [dist_sq_eq]; ring] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with s h
  have pos := NNReal.coe_pos.mpr h
  rw [div_pow, scalar_sq, P.pairing.smul_left, CatZeroCone.norm_smul, CatZeroCone.norm_smul]
  field_simp
  ring

end
end V87
