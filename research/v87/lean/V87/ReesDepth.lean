import V87.Adelic
import V87.ReesLimit
import V87.Regularized

/-!
Product estimates in the actual scaled Rees geometry, including the
intrinsic distance obtained from the arithmetic pairing. The outer
depth is chosen after the two limits defining reesDistance.
-/

open CatZeroCone Filter Topology NumberField IsDedekindDomain FiltrationCone Finset
open scoped NNReal RealInnerProductSpace

namespace V87
noncomputable section

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L}
  {x y : X} {A B C : ℝ}

/-- The scaled distance satisfies all four comparison inequalities. -/
theorem compatible_rees (P : (HeightOneSpectrum (𝓞 L))) :
    Compatible (P.pairing (X := X)) (reesDistance (X := X) P) where
  nonneg := reesDistance_nonneg P
  symm := reesDistance_symm P
  triangle := reesDistance_triangle P
  upper x y := by
    have le := (reesDistance_loss P y x).1
    rw [reesDistance_symm P y x, dist_comm y x, dist_sq_eq] at le
    linarith only [le]
  four a b x y := by linarith only [rees_four P a b x y]

/-- At every finite place the charge data alone recover all distances
on the height-zero locus. -/
theorem observed_exact (P : (HeightOneSpectrum (𝓞 L))) (hx : (filtration X).Cap x 0)
    (hy : (filtration X).Cap y 0) :
    observed (P.pairing (X := X)) x y = dist x y :=
  ((compatible_observed _).exact ..).mpr (pairing_eq_of_height_zero P
    (fun a => le_antisymm (hx a) lipschitzHeight_nonneg)
    (fun a => le_antisymm (hy a) lipschitzHeight_nonneg))

/-- The arithmetic product estimate without a chosen height cutoff.
Use any finite caps on x and y, and any lower bound at their sum. -/
theorem gain_le (hx : (filtration X).Cap x A) (hy : (filtration X).Cap y B)
    (floor : ∀ u, (filtration X).Cap (x ∔ y) u → C ≤ u)
    (S : Finset (HeightOneSpectrum (𝓞 L))) (z : (HeightOneSpectrum (𝓞 L)) → X) :
    ∑ P ∈ S, P.normalizedLogNorm * gain P.pairing x y (z P) ≤ A + B - C := by
  let T (a : X) := ∑ P ∈ S, P.normalizedLogNorm * P.pairing.pair a (z P)
  let G := (∑ P ∈ S, P.normalizedLogNorm * ‖z P‖).toNNReal
  have loc : IsLocalSum G T := ⟨S, z, Real.le_coe_toNNReal _, rfl⟩
  have bound := floor _ (closed_add loc hx hy)
  simp only [gain, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  unfold T at bound
  linarith only [bound]

theorem cap_zero_floor (u : ℝ) (hu : (filtration X).Cap x u) : 0 ≤ u :=
  (lipschitzHeight_nonneg (Λ := 0) (x := x)).trans (hu 0)

variable (S : Finset (HeightOneSpectrum (𝓞 L))) (t : (HeightOneSpectrum (𝓞 L)) → ℝ≥0)

/-- Each prime can be probed at a different depth. All errors are
paid for by one height gap, independent of the number of primes. -/
theorem rees_budget (hx : (filtration X).Cap x A) (hy : (filtration X).Cap y B)
    (floor : ∀ u, (filtration X).Cap (x ∔ y) u → C ≤ u)
    (ht : ∀ P ∈ S, 0 < (t P : ℝ)) :
    ∑ P ∈ S, P.normalizedLogNorm * (t P : ℝ) * error (reesDistance (X := X) P) x y (t P) ≤
      4 * (A + B - C) :=
  distance_budget (X := X) (w := fun p : (HeightOneSpectrum (𝓞 L)) => p.normalizedLogNorm)
    (B := fun p : (HeightOneSpectrum (𝓞 L)) => p.pairing (X := X)) (r := fun p : (HeightOneSpectrum (𝓞 L)) => reesDistance (X := X) p)
    (S := S) (x := x) (y := y) (D := A + B - C)
    (fun P _ => P.normalizedLogNorm_pos.le) (fun p : (HeightOneSpectrum (𝓞 L)) => compatible_rees (X := X) p)
    t ht (gain_le hx hy floor S (fun p => t p • x)) (gain_le hx hy floor S (fun p => t p • y))

/-- The stronger distance-only estimate holds for the least compatible
distance. It bounds every intermediate contraction as well. -/
theorem observed_budget (hx : (filtration X).Cap x A) (hy : (filtration X).Cap y B)
    (floor : ∀ u, (filtration X).Cap (x ∔ y) u → C ≤ u)
    (ht : ∀ P ∈ S, 0 < (t P : ℝ)) :
    ∑ P ∈ S, P.normalizedLogNorm * (t P : ℝ) *
      (dist x y - observed (P.pairing (X := X)) (t P • x) (t P • y) / (t P : ℝ)) ^ 2 ≤ 4 * (A + B - C) :=
  distance_budget_only (X := X) (w := fun p : (HeightOneSpectrum (𝓞 L)) => p.normalizedLogNorm)
    (B := fun p : (HeightOneSpectrum (𝓞 L)) => p.pairing (X := X)) (r := fun p : (HeightOneSpectrum (𝓞 L)) => observed (X := X) (p.pairing (X := X)))
    (S := S) (x := x) (y := y) (D := A + B - C)
    (fun P _ => P.normalizedLogNorm_pos.le)
    (fun p : (HeightOneSpectrum (𝓞 L)) => compatible_observed (X := X) (p.pairing (X := X))) t ht (gain_le hx hy floor S)

variable (P : HeightOneSpectrum (𝓞 L))

theorem one_depth (hx : (filtration X).Cap x A) (hy : (filtration X).Cap y B)
    (floor : ∀ u, (filtration X).Cap (x ∔ y) u → C ≤ u)
    (s : ℝ≥0) (hs : 0 < (s : ℝ)) :
    P.normalizedLogNorm * (s : ℝ) *
      (dist x y - observed (P.pairing (X := X)) (s • x) (s • y) / (s : ℝ)) ^ 2 ≤ 4 * (A + B - C) := by
  simpa only [sum_singleton] using observed_budget {P} (fun _ => s) hx hy floor (fun _ _ => hs)

theorem normalized_bounds (s : ℝ≥0) (hs : 0 < (s : ℝ)) :
    observed (P.pairing (X := X)) (s • x) (s • y) / (s : ℝ) ≤
      reesDistance P (s • x) (s • y) / (s : ℝ) ∧
    reesDistance P (s • x) (s • y) / (s : ℝ) ≤ dist x y := by
  refine ⟨div_le_div_of_nonneg_right ((compatible_rees (X := X) P).least ..) hs.le,
    (div_le_iff₀' hs).mpr ?_⟩
  rw [← dist_smul_smul]
  exact reesDistance_le ..

theorem affine_exact (hx : (filtration X).Cap x A) (hy : (filtration X).Cap y B)
    (floor : ∀ u, (filtration X).Cap (x ∔ y) u → A + B ≤ u)
    (s : ℝ≥0) (hs : 0 < (s : ℝ)) :
    observed (P.pairing (X := X)) (s • x) (s • y) = (s : ℝ) * dist x y ∧
      reesDistance P (s • x) (s • y) = (s : ℝ) * dist x y := by
  have step := one_depth P hx hy floor s hs
  rw [sub_self, mul_zero] at step
  have le := nonpos_of_mul_nonpos_right step (mul_pos P.normalizedLogNorm_pos hs)
  have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm le (sq_nonneg _)))
  obtain ⟨lo, hi⟩ := normalized_bounds (x := x) (y := y) P s hs
  rw [mul_comm (s : ℝ)]
  exact ⟨(div_eq_iff hs.ne').mp eq.symm, (div_eq_iff hs.ne').mp (hi.antisymm (eq.trans_le lo))⟩

end
end V87
