import V88.ExactRows

/-! Reducing a column with excessive mass strictly decreases the product
objective by a uniform factor. -/
namespace V88.ExactSupport
open Finset
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {F : X → X → ℝ} {v : X → ℝ}

def adjust (v : X → ℝ) (d : ℝ) (j y : X) := v y * (if j = y then 1-d else 1)

variable {d q : ℝ} (hF : ∀ i j, 0 ≤ F i j) (hd : ∀ i, 0 < F i i) (hv : ∀ i, 0 < v i)

omit [Fintype X] in
theorem adj_pos (hd1 : d < 1) (j y : X) (h : ∀ i, 0 < v i) : 0 < adjust v d j y := by
  apply mul_pos (h y)
  split
  · exact sub_pos.mpr hd1
  · exact one_pos

include hF hd hv

theorem row_adjust (j x : X) : row F (adjust v d j) x =
    row F v x * (1-d * entry F v x j) := by
  have hh (y : X) : F x y * adjust v d j y =
      F x y * v y - if j = y then d*(F x y*v y) else 0 := by
    unfold adjust
    split <;> ring
  calc
    _ = row F v x - d*(F x j*v j) := by
      simp only [row,hh,Finset.sum_sub_distrib,Finset.sum_ite_eq,mem_univ,ite_true]
    _ = _ := by
      have hp := (positive hF hd hv x).ne'
      unfold entry
      field_simp

theorem cost_adjust (hd1 : d < 1) (j : X) :
    cost F (adjust v d j) * (1-d) =
    cost F v * ∏ x, (1-d*entry F v x j) := by
  have hh : ∏ y, adjust v d j y = (∏ y, v y) * (1-d) := by
    simp only [adjust,Finset.prod_mul_distrib,Finset.prod_ite_eq,mem_univ,ite_true]
  have hp := (sub_pos.mpr hd1).ne'
  simp only [cost,hh,row_adjust hF hd hv,Finset.prod_mul_distrib]
  rw [div_mul_eq_div_div,div_mul_cancel₀ _ hp,div_mul_eq_mul_div]

theorem improve (hd0 : 0 < d) (hd1 : d < 1) (j : X)
    (hj : q ≤ ∑ x, entry F v x j) :
    cost F (adjust v d j) * ((1-d)*(1+d*q)) ≤ cost F v := by
  have hn := (Finset.prod_pos (s := univ) fun i _ => hd i).le.trans (lower hF hd hv)
  have hu (i : X) : d*entry F v i j ≤ 1 :=
    (mul_le_of_le_one_left (nonneg hF hd hv i j) hd1.le).trans (at_most_one hF hd hv i j)
  have hs := shrink univ (fun i => d*entry F v i j)
    (fun i => mul_nonneg hd0.le (nonneg hF hd hv i j))
    hu
  rw [← Finset.mul_sum] at hs
  rw [← mul_assoc,cost_adjust hF hd hv hd1, mul_assoc]
  apply mul_le_of_le_one_right hn
  rw [mul_comm]
  apply le_trans _ hs
  have hprod := Finset.prod_nonneg (s := univ) (fun i _ =>
    sub_nonneg.mpr (hu i))
  exact mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hj hd0.le) _) hprod

end
end V88.ExactSupport
