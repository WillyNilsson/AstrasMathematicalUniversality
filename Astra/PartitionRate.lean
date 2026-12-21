module

public import Astra.Partition
public import Astra.SplitRate

/-!
# A quantitative partition at every sufficiently large length

Every exact two-sphere contains every color. The number of colors is
at least the volume of a two-ball divided by 1 + 880 n^(-1/10).
The cardinality comparison refers to colors, not to the individual
sizes of the classes.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter
open scoped Classical
noncomputable section

variable {n j x z B : ℕ}

namespace Split

theorem partitionRate :
    ∀ᶠ n : ℕ in atTop, ∃ (Y : Type) (_ : Fintype Y), TwoColors n Y ∧
      (volume n 2:ℝ) ≤ (1+880*(n:ℝ)^(-(1/10:ℝ)))*Fintype.card Y := by
  obtain ⟨J,gap⟩ := dyadicDense
  filter_upwards [eventually_ge_atTop (128*(2^J)^20)] with n large
  obtain ⟨j,hj,low,hi⟩ := scaleChoice J n large
  let x := 2^j
  have np : 0 < n := (show 0 < 128*(2^j)^20 by positivity).trans_le low
  obtain ⟨big,first,last⟩ := gap j hj x rfl
  obtain ⟨B,_,h,⟨Y,_,col,eq⟩⟩ := partition big rfl first last low
  have xp : 0 < x := by omega
  have rt : (n:ℝ)^((10:ℝ)⁻¹) ≤ 8*(x:ℝ)^2 := by
    have h' : (n:ℝ) ≤ (8*(x:ℝ)^2)^10 := by exact_mod_cast hi
    have u := Real.rpow_le_rpow (by positivity) h'
      (show (0:ℝ) ≤ (↑(10:ℕ):ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by decide)] at u
    exact_mod_cast u
  have loss : (x^2+50)^2 ≤ (x^2+110)*x^2 := by nlinarith
  have num : volume n 2*x^2 ≤ (x^2+110)*Fintype.card Y := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < x^2 by positivity)
    have vol : 2*volume n 2 ≤ (n+1)^2 := by linarith only [ballDouble n,np]
    linarith only [Nat.mul_le_mul_left ((x^2)^2) vol,Nat.pow_le_pow_left h 2,
      Nat.mul_le_mul_right (B^2) loss,Nat.mul_le_mul_left ((x^2+110)*x^2) eq.le,
      Nat.mul_le_mul_left ((x^2+110)*x^2) eq.ge]
  have firstPrice : (volume n 2:ℝ) ≤ (1+110/(x:ℝ)^2)*Fintype.card Y := by
    rw [show (1:ℝ)+110/(x:ℝ)^2=((x:ℝ)^2+110)/(x:ℝ)^2 by field_simp,
      div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast num
  refine ⟨Y,inferInstance,col,firstPrice.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right ?_ _) (Nat.cast_nonneg _))⟩
  rw [one_div,Real.rpow_neg (by positivity),←div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [rt]

end Split

theorem twoPartitionRate :
    ∀ᶠ n : ℕ in atTop, ∃ (Y : Type) (_ : Fintype Y), TwoColors n Y ∧
      (volume n 2:ℝ) ≤ (1+880*(n:ℝ)^(-(1/10:ℝ)))*Fintype.card Y :=
  Split.partitionRate

end
end Astra.Hamming
