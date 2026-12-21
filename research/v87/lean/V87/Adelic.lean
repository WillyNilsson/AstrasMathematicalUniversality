import V87.Secant

/-!
For a finite set of places, a height gap bounds the combined loss.
The references needed in the proof are only the magnified endpoints.
The assertion allows the metric reconstructed from pairing data alone.
-/

open Finset
open CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace V87
noncomputable section

variable {X : Type*} [CatZeroCone X]

variable {ι : Type*} (S : Finset ι) (w : ι → ℝ)
  (B : ι → BusemannPairing X 1) (r : ι → X → X → ℝ)

def error (r : X → X → ℝ) (x y : X) (t : ℝ≥0) : ℝ :=
  (dist x y - r (t • x) (t • y) / (t : ℝ)) ^ 2 +
    spread r (t • x) (t • y) / (t : ℝ)^2

variable {S w B r} {x y : X} {D : ℝ}

theorem distance_budget (hw : ∀ i ∈ S, 0 ≤ w i) (h : ∀ i, Compatible (B i) (r i))
    (t : ι → ℝ≥0) (ht : ∀ i ∈ S, 0 < (t i : ℝ))
    (left : ∑ i ∈ S, w i * gain (B i) x y (t i • x) ≤ D)
    (right : ∑ i ∈ S, w i * gain (B i) x y (t i • y) ≤ D) :
    ∑ i ∈ S, w i * (t i : ℝ) * error (r i) x y (t i) ≤ 4 * D := by
  apply le_trans _ (show 2 * ((∑ i ∈ S, w i * gain (B i) x y (t i • x)) +
    (∑ i ∈ S, w i * gain (B i) x y (t i • y))) ≤ 4 * D by linarith only [left, right])
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_add, mul_left_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h i).scale x y (t i) (ht i hi)) (hw i hi)

theorem distance_budget_only (hw : ∀ i ∈ S, 0 ≤ w i) (h : ∀ i, Compatible (B i) (r i))
    (t : ι → ℝ≥0) (ht : ∀ i ∈ S, 0 < (t i : ℝ))
    (bd : ∀ z : ι → X, ∑ i ∈ S, w i * gain (B i) x y (z i) ≤ D) :
    ∑ i ∈ S, w i * (t i : ℝ) * (dist x y - r i (t i • x) (t i • y) / (t i : ℝ)) ^ 2 ≤
      4 * D := by
  refine le_trans ?_ (distance_budget hw h t ht (bd _) (bd _))
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right ?_) (mul_nonneg (hw i hi) (t i).coe_nonneg)
  exact div_nonneg ((h i).spread_nonneg ..) (sq_nonneg _)

end
end V87
