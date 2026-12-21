import V88.Integer

/-!
Amplify the block detectors and round only once. The assembled array can use
any integral structure constants. Their absolute sum controls the gap.
-/

open Finset Submodule
open Fintype (card)

noncomputable section

namespace V88.Block

variable {ι Y J : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
    [∀ i, Fintype (X i)] [Fintype Y] [Fintype J]

/-- Images of tuples of standard basis vectors specify an arbitrary multilinear
way to assemble a single array from the blocks. -/
def assemble (P : (∀ i, X i) → Y → ℤ) (v : ∀ i, X i → ℤ) (y : Y) : ℤ :=
  ∑ a : ∀ i, X i, (∏ i, v i (a i)) * P a y

/-- Pull a linear test on the output back to a real multilinear form. -/
def pull (P : (∀ i, X i) → Y → ℤ) (z : Y → ℤ) :
    ContinuousMultilinearMap ℝ (fun i => EuclideanSpace ℝ (X i)) ℝ :=
  ∑ a : ∀ i, X i, (ContinuousMultilinearMap.mkPiRing ℝ ι ((z ⬝ᵥ P a : ℤ) : ℝ)
    ).compContinuousLinearMap (fun i => PiLp.proj 2 (fun _ : X i => ℝ) (a i))

theorem pull_apply (P : (∀ i, X i) → Y → ℤ) (z : Y → ℤ)
    (v : ∀ i, EuclideanSpace ℝ (X i)) :
    pull P z v = ∑ a : ∀ i, X i, (∏ i, v i (a i)) * ((z ⬝ᵥ P a : ℤ) : ℝ) := by
  simp [pull, ContinuousMultilinearMap.mkPiRing_apply]

theorem pull_cast (P : (∀ i, X i) → Y → ℤ) (z : Y → ℤ)
    (v : ∀ i, X i → ℤ) :
    pull P z (fun i => Z (X i) (v i)) = ((z ⬝ᵥ assemble P v : ℤ) : ℝ) := by
  rw [pull_apply]
  simp only [coordinate, dotProduct, assemble, mul_sum, Int.cast_sum, Int.cast_mul,
    Int.cast_prod]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- A convenient dimension-dependent estimate, sufficient for exponential cutoffs. -/
theorem pull_bound (P : (∀ i, X i) → Y → ℤ) (z : Y → ℤ) :
    ‖pull P z‖ ≤ ∑ a : ∀ i, X i, |((z ⬝ᵥ P a : ℤ) : ℝ)| := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
  intro v
  rw [pull_apply, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul, norm_prod, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => PiLp.norm_apply_le (v i) (a i))) (abs_nonneg _)
def cost (P : (∀ i, X i) → Y → ℤ) (m : ℕ) :=
  (m : ℝ) * ∑ a : ∀ i, X i, ∑ y, |(P a y : ℝ)|

theorem cost_bound (P : (∀ i, X i) → Y → ℤ) {z : Y → ℤ} {m : ℕ}
    (small : ∀ y, |z y| ≤ (m : ℤ)) : ‖pull P z‖ ≤ cost P m := by
  refine (pull_bound P z).trans ?_
  unfold cost
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [dotProduct, Int.cast_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast small y) (abs_nonneg _)

theorem span_test (U : J → Y → ℤ) (z : Y → ℤ) (zero : ∀ j, z ⬝ᵥ U j = 0)
    {w : Y → ℤ} (hw : ∃ c : J → ℤ, ∀ y, w y = ∑ j, c j * U j y) :
    z ⬝ᵥ w = 0 := by
  obtain ⟨c, hc⟩ := hw
  simp only [dotProduct, hc, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  calc _ = c j * (z ⬝ᵥ U j) := by
           rw [dotProduct, mul_sum]
           exact sum_congr rfl fun _ _ => by ring
       _ = 0 := by rw [zero, mul_zero]

variable [∀ i, Nonempty (X i)]

/-- Finite quantitative form of the passage to blocks. For every integer multiplier
and modulus in the gap range, one can approximate the assembled target by the
prescribed global list plus a multiple of the modulus with an explicit error. -/
theorem approximate (P : (∀ i, X i) → Y → ℤ) (U : J → Y → ℤ)
    (A R : ∀ i, Set (X i → ℤ)) (B q : ι → ℝ) (H : Set (Finset ι))
    (spans : ∀ i, span ℝ (Z (X i) '' A i) = ⊤)
    (pos : ∀ i, 0 < q i) (nonneg : ∀ i, 0 ≤ B i)
    (bound : ∀ i, ∀ b ∈ R i, ‖Z (X i) b‖ ≤ B i)
    (cover : ∀ s ∈ H, ∀ v : ∀ i, X i → ℤ, (∀ i, v i ∈ choices A R s i) →
      ∃ c : J → ℤ, ∀ y, assemble P v y = ∑ j, c j * U j y)
    {x : ∀ i, X i → ℤ}
    (detect : ∀ i z, ‖Z (X i) z‖ ≤ q i → (∀ v ∈ R i, z ⬝ᵥ v = 0) → z ⬝ᵥ x i = 0)
    {m : ℕ} (hm : 0 < m)
    (gap : ∀ t : Finset ι, t ∉ H → cost P m * ∏ i,
      t.piecewise (fun j => 3 * ((card (X j) : ℝ) ^ 3 / q j)) B i < 1) (a : ℤ) :
    ∃ (k : J → ℤ) (w : Y → ℤ), ∀ y,
      |a * assemble P x y - (∑ j, k j * U j y + w y * m)| ≤
        (card Y : ℤ) ^ 3 + ∑ j, |U j y| := by
  apply exists_abs_sub_le_of_orthogonal (S := fun y => a * assemble P x y) (R := U) hm
  intro z small zero
  have large (t : Finset ι) (ht : t ∉ H) : ‖pull P z‖ * ∏ i,
      t.piecewise (fun j => 3 * ((card (X j) : ℝ) ^ 3 / q j)) B i < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (cost_bound P small) ?_) (gap t ht)
    refine prod_nonneg fun i _ => ?_
    by_cases h : i ∈ t
    · simp only [piecewise_eq_of_mem _ _ _ h]
      have := pos i
      positivity
    · simpa [h] using nonneg i
  have fail := integer (pull P z) A R B q H spans pos
    (fun v => ⟨_, pull_cast P z v⟩)
    bound (fun s hs v hv => by
      rw [pull_cast, span_test U z zero (cover s hs v hv), Int.cast_zero]) detect large
  rw [pull_cast, Int.cast_eq_zero] at fail
  change z ⬝ᵥ (a • assemble P x) = 0
  rw [dotProduct_smul, fail, smul_zero]

end V88.Block
