import V88.Relay

/-!
Numerical certificate in natural units for the six ordered pairs
on a Euclidean right triangle. The output has no translated copy.
-/

open V87 Coupled Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped RealInnerProductSpace

noncomputable section

namespace V88.Relay

def six (x y : Triangle.Point) :=
  original x y (fun s => (left s).1) (fun s => (right s).1)

theorem six_relay {K : Type} [Field K] (p : PlanePrice (trivAV K))
    (x y z : Triangle.Point) :
    p.center (six x y) ≤ dist 0 z * log 2 +
      ((dist 0 x + dist 0 y + dist z x + dist z y)/2) * log 3 := by
  apply (upper p x y z (fun s => (left s).1) (fun s => (right s).1)).trans
  have eq : log 6 = log 3 + log 2 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
  simp [bound, Region.cost, Slots, eq]
  linarith

private theorem estimates (x y : Triangle.Point) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (orth : ⟪x,y⟫ = 0) :
    let z := (0.0934 : ℝ) • (x+y)
    dist 0 z ≤ 0.132087547 ∧ dist z x ≤ 0.911398442 ∧ dist z y ≤ 0.911398442 := by
  dsimp only
  have oth : ⟪y,x⟫ = 0 := (real_inner_comm x y).trans orth
  refine ⟨?_,?_,?_⟩
  · apply (sq_le_sq₀ dist_nonneg (by norm_num)).mp
    rw [dist_zero_left, norm_smul, mul_pow, norm_add_sq_real, hx, hy, orth]
    norm_num
  · apply (sq_le_sq₀ dist_nonneg (by norm_num)).mp
    rw [dist_eq_norm, norm_sub_sq_real, norm_smul, mul_pow, norm_add_sq_real,
      real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hx, hy, orth, oth]
    norm_num
  · apply (sq_le_sq₀ dist_nonneg (by norm_num)).mp
    rw [dist_eq_norm, norm_sub_sq_real, norm_smul, mul_pow, norm_add_sq_real,
      real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hx, hy, orth]
    norm_num

theorem right_angle {K : Type} [Field K] (p : PlanePrice (trivAV K))
    (x y : Triangle.Point) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (orth : ⟪x,y⟫ = 0) :
    p.center (six x y) < 2.191441929 ∧ (2.191441929:ℝ) < 2 * log 3 := by
  let z := (0.0934 : ℝ) • (x+y)
  obtain ⟨ht,hr,hs⟩ := estimates x y hx hy orth
  have ht' : dist 0 z ≤ 0.132087547 := ht
  have hu : (dist 0 x + dist 0 y + dist z x + dist z y)/2 ≤ 1.911398442 := by
    rw [dist_zero_left, dist_zero_left, hx, hy]
    exact (by change dist z x ≤ _ at hr; change dist z y ≤ _ at hs; linarith)
  refine ⟨lt_of_le_of_lt (six_relay p x y z) ?_, by linarith [log_three_gt_d9]⟩
  have a := mul_le_mul ht' log_two_lt_d9.le (by positivity) (by norm_num)
  have b := mul_le_mul hu log_three_lt_d9.le (by positivity) (by norm_num)
  exact lt_of_le_of_lt (add_le_add a b) (by norm_num)

end V88.Relay
