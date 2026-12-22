import V88.ReadCount

/-! Row sums bound the pulled-back integer tests independently of
the output matrix dimensions. -/
namespace V88.ReadRank
open Finset Matrix
noncomputable section

variable {X R C T : Type} [Fintype X] [Fintype C] [Fintype T]

def eval (L : R → C → X → ℤ) (u : X → ℤ) : Matrix R C ℤ :=
  Matrix.of (fun i j => L i j ⬝ᵥ u)

def magnitude (L : R → C → X → ℤ) (i : R) := ∑ j, ∑ x, |L i j x|

def pulled (L : R → C → X → ℤ) (e : T → C) (a : T → ℤ) (i : R) (x : X) :=
  ∑ j, L i (e j) x * a j

omit [Fintype C] in
theorem evaluate (L : R → C → X → ℤ) (u : X → ℤ) (e : T → C) (a : T → ℤ) (i : R) :
    act (eval L u) e a i = pulled L e a i ⬝ᵥ u := by
  simp only [act,eval,of_apply,pulled,dotProduct,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem control (L : R → C → X → ℤ) {e : T → C} (he : Function.Injective e)
    {b : ℕ} (a : T → ℤ) (ha : ∀ j, |a j| ≤ b) (i : R) :
    ∑ x, |pulled L e a i x| ≤ magnitude L i * b := by
  classical
  calc
    _ ≤ ∑ x, ∑ j, |L i (e j) x * a j| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ∑ j, |L i (e j) x| * (b:ℤ) := by
      exact sum_le_sum fun _ _ => sum_le_sum fun j _ =>
        (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (ha j) (abs_nonneg _))
    _ ≤ _ := by
      rw [sum_comm]
      simp_rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← sum_image (f := fun j => ∑ x, |L i j x|) he.injOn]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        sum_nonneg fun _ _ => abs_nonneg _

theorem value {H : ℕ} (u : X → ℤ) (hu : ∀ x, |u x| ≤ H) (h : X → ℤ) :
    |h ⬝ᵥ u| ≤ (∑ x, |h x|)*H := by
  unfold dotProduct
  rw [sum_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ =>
    (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)))

end
end V88.ReadRank
