import V88.ExactProd

/-! Diagonal scaling of a nonnegative matrix with positive diagonal.
The normalized rows have mass one. -/
namespace V88.ExactSupport
open Finset
noncomputable section

variable {X : Type} [Fintype X] (F : X → X → ℝ) (v : X → ℝ)

def row (x : X) := ∑ y, F x y * v y

def entry (x y : X) := F x y * v y / row F v x

def cost := (∏ x, row F v x) / ∏ x, v x

variable {F v} (hF : ∀ i j, 0 ≤ F i j) (hd : ∀ i, 0 < F i i) (hv : ∀ i, 0 < v i)
include hF hd hv

theorem positive (x : X) : 0 < row F v x :=
  (mul_pos (hd x) (hv x)).trans_le
    (Finset.single_le_sum (f := fun y => F x y * v y)
      (fun i _ => mul_nonneg (hF x i) (hv i).le) (mem_univ x))

theorem lower : ∏ i, F i i ≤ cost F v := by
  apply (le_div_iff₀ (Finset.prod_pos fun i _ => hv i)).mpr
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => (mul_pos (hd i) (hv i)).le)
    (fun x _ => Finset.single_le_sum (f := fun y => F x y * v y)
      (fun i _ => mul_nonneg (hF x i) (hv i).le) (mem_univ x))

theorem nonneg (x y : X) : 0 ≤ entry F v x y :=
  div_nonneg (mul_nonneg (hF x y) (hv y).le) (positive hF hd hv x).le

theorem rows (x : X) : ∑ y, entry F v x y = 1 := by
  simp only [entry,div_eq_mul_inv,← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self (positive hF hd hv x).ne'

theorem at_most_one (x y : X) : entry F v x y ≤ 1 :=
  (Finset.single_le_sum (f := entry F v x) (fun j _ => nonneg hF hd hv x j)
    (mem_univ y)).trans_eq (rows hF hd hv x)

end
end V88.ExactSupport
