import V88.ExactJoint
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-! A bounded solution of each consistent sign system, via integer minors. -/
namespace V88.ExactSupport
open Finset Matrix
noncomputable section

variable {S : Type} [DecidableEq S] [Fintype S]

theorem det_upper (A : Matrix S S ℝ) (hA : ∀ i j, |A i j| ≤ 1) :
    |A.det| ≤ (Fintype.card S).factorial := by
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm S, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro σ _
      have h : |(↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      rw [abs_mul,h,one_mul,Finset.abs_prod]
      simpa using (Finset.prod_le_prod₀ (s := univ)
        (fun i _ => abs_nonneg (A (σ i) i)) (fun i _ => hA (σ i) i))
    _ = _ := by simp [Fintype.card_perm]

theorem det_lower (A : Matrix S S ℝ)
    (hi : ∀ i j, ∃ z : ℤ, A i j = z) (hu : IsUnit A) : 1 ≤ |A.det| := by
  choose z hz using hi
  let B : Matrix S S ℤ := Matrix.of z
  have he : (Int.castRingHom ℝ).mapMatrix B = A := by
    ext i j
    exact (hz i j).symm
  have hd : (B.det:ℝ) = A.det := by
    change (Int.castRingHom ℝ) B.det = _
    rw [RingHom.map_det,he]
  have hb : B.det ≠ 0 := by
    intro h
    apply ((Matrix.isUnit_iff_isUnit_det A).mp hu).ne_zero
    rw [← hd,h,Int.cast_zero]
  rw [← hd]
  exact Short.integer_lo _ hb

theorem solve (A : Matrix S S ℝ)
    (hi : ∀ i j, ∃ z : ℤ, A i j = z) (hA : ∀ i j, |A i j| ≤ 1)
    (hu : IsUnit A) (v : S → ℝ) (h : A *ᵥ v = fun _ => 1) (j : S) :
    |v j| ≤ (Fintype.card S).factorial := by
  have hc : A.cramer (fun _ => 1) = A.det • v := by
    rw [← h,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  have ht := congrFun hc j
  rw [Matrix.cramer_apply,Pi.smul_apply,smul_eq_mul] at ht
  apply (le_mul_of_one_le_left (abs_nonneg _) (det_lower A hi hu)).trans
  rw [← abs_mul,← ht]
  apply det_upper
  intro i k
  rw [Matrix.updateCol_apply]
  split
  · simp
  · exact hA i k

end
end V88.ExactSupport
