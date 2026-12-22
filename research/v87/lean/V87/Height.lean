import New.Lift.Height.Lipschitz

/-!
A finite family of primes may test one direction with independently
chosen nonnegative real depths. The local pairing need only be
homogeneous in its first argument. In particular we do not pull a
depth out of its second argument.

The proof adapts the scaling argument of Alpöge, Anonymous and Claude,
as given in Luke Sernau's abc-lean edition, theorem
`FiltrationCone.excess_le_add_sqrt` (New/WittVanishing/DigitHeight/DivisorPairing).
Here only the height comparison and the upper and lower bounds for the
local charges are used. No principal divisor is needed.

This concerns the lattice pairing in the scaled limit. Equality of
these pairings does not assert preservation of the inner product by
ordinary reduction modulo one fixed prime.
-/

open NumberField IsDedekindDomain Discrete CatZeroCone ModP FiltrationCone Finset
open scoped NNReal RealInnerProductSpace

namespace V87

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L}
  {x y : X} {Λ : ℝ≥0}

/-- A local sum supported at the direction x. Its value has a
quadratic upper bound with equality at x. -/
private theorem ray_estimate {m : ℝ} (hm : 0 ≤ m) {T : X → ℝ}
    (localSum : IsLocalSum (Λ / 2) T) (attains : m * ‖x‖ ^ 2 ≤ T x)
    (cap : ∀ u, T u ≤ m * ‖x‖ * ‖u‖) :
    T y - m * ⟪y, x⟫ ≤ lipschitzHeight Λ y +
      ‖y‖ * √(m * (2 * lipschitzHeight Λ x)) := by
  have twoH : 0 ≤ 2 * lipschitzHeight Λ x :=
    mul_nonneg zero_le_two lipschitzHeight_nonneg
  rw [← sub_le_iff_le_add', Real.sqrt_mul hm, ← mul_assoc]
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq
    (mul_nonneg (CatZeroCone.norm_nonneg y) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _) ?_
  intro t
  have test := localSum.lipschitzHeight_coneAdd_sub_le (Λ := 0) (x := t • y) (y := x)
  rw [zero_add, mul_div_cancel₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0),
    localSum.map_smul, lipschitzHeight_smul] at test
  have quad : T (t • y ∔ x) ≤ m * ((‖t • y ∔ x‖ ^ 2 + ‖x‖ ^ 2) / 2) := by
    refine (cap _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [two_mul_le_add_sq ‖x‖ ‖t • y ∔ x‖]) hm
  rw [norm_coneAdd_sq, CatZeroCone.norm_smul, CatZeroCone.inner_smul_left] at quad
  rw [mul_pow, mul_pow, Real.sq_sqrt hm, Real.sq_sqrt twoH]
  linarith only [quad, test, attains, lipschitzHeight_nonneg (Λ := 0) (x := t • y ∔ x)]

/-- The arithmetic weight of a finite collection of depths. -/
noncomputable def totalDepth (S : Finset (HeightOneSpectrum (𝓞 L)))
    (d : HeightOneSpectrum (𝓞 L) → ℝ≥0) : ℝ :=
  ∑ P ∈ S, P.normalizedLogNorm * (d P : ℝ)

/-- The upper bound pays for the excess at every chosen prime in
one inequality. The lower bound is termwise. -/
theorem adelic_ray_bound (S : Finset (HeightOneSpectrum (𝓞 L)))
    (d : HeightOneSpectrum (𝓞 L) → ℝ≥0)
    (large : 2 * (totalDepth S d * ‖x‖) ≤ Λ) :
    let b := ∑ P ∈ S, P.normalizedLogNorm * P.pairing.pair y (d P • x)
    totalDepth S d * ⟪y, x⟫ ≤ b ∧
      b - totalDepth S d * ⟪y, x⟫ ≤ lipschitzHeight Λ y +
        ‖y‖ * √(totalDepth S d * (2 * lipschitzHeight Λ x)) := by
  let T (u : X) := ∑ P ∈ S, P.normalizedLogNorm * P.pairing.pair u (d P • x)
  have lower (u : X) : totalDepth S d * ⟪u, x⟫ ≤ T u := by
    rw [totalDepth, sum_mul]
    refine sum_le_sum fun P _ => ?_
    rw [mul_assoc, ← CatZeroCone.inner_smul_right]
    exact mul_le_mul_of_nonneg_left (P.pairing.inner_le_pairing ..) P.normalizedLogNorm_pos.le
  have hm : 0 ≤ totalDepth S d :=
    sum_nonneg fun P _ => mul_nonneg P.normalizedLogNorm_pos.le (d P).coe_nonneg
  have localSum : IsLocalSum (Λ / 2) T := by
    refine ⟨S, fun P => d P • x, ?_, rfl⟩
    have le : totalDepth S d * ‖x‖ ≤ (↑Λ : ℝ) / 2 := (le_div_iff₀' two_pos).2 large
    simpa only [totalDepth, sum_mul, mul_assoc, CatZeroCone.norm_smul,
      NNReal.coe_div, NNReal.coe_ofNat] using le
  refine ⟨lower _, ray_estimate hm localSum (by simpa [inner_self] using lower x) ?_⟩
  intro u
  rw [totalDepth, sum_mul, sum_mul]
  refine sum_le_sum fun P _ => ?_
  have h := (le_abs_self _).trans (P.pairing.abs_pair_le u (d P • x))
  rw [one_mul, CatZeroCone.norm_smul] at h
  simp only [mul_assoc] at h ⊢
  exact mul_le_mul_of_nonneg_left h P.normalizedLogNorm_pos.le

/-- Zero height at every Lipschitz scale rules out an excess in
the scaled local charge, even at any single specified prime. -/
theorem pairing_eq_of_height_zero (P : HeightOneSpectrum (𝓞 L))
    (hy : ∀ r, lipschitzHeight r y = 0) (hx : ∀ r, lipschitzHeight r x = 0) :
    P.pairing.pair y x = ⟪y, x⟫ := by
  let d : HeightOneSpectrum (𝓞 L) → ℝ≥0 := fun _ => 1
  have h := adelic_ray_bound (x := x) (y := y) {P} d
    (Real.le_coe_toNNReal (2 * (totalDepth {P} d * ‖x‖)))
  simp [hx, hy, totalDepth, d] at h
  exact le_antisymm (le_of_mul_le_mul_left h.2 P.normalizedLogNorm_pos)
    (P.pairing.inner_le_pairing ..)

/-- Information points have exactly their generic pairing at every
fixed prime. The entropy interpretation uses finite observations. -/
theorem pairing_info_eq {α β : Type} (X : FiltrationCone L) (P : HeightOneSpectrum (𝓞 L))
    (f : SampleSpace → α) (g : SampleSpace → β) :
    P.pairing.pair (info X f) (info X g) = ⟪info X f, info X g⟫ :=
  pairing_eq_of_height_zero P (fun _ => lipschitzHeight_info _) (fun _ => lipschitzHeight_info _)

end V87
