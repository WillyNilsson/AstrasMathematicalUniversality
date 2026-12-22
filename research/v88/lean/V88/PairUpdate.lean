import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The two rank-one perturbations after using a unimodular basis
on each side. The determinant calculation includes the full power. -/
namespace V88.Paired
open Finset Matrix
noncomputable section

variable {K I : Type} [DecidableEq I] [Fintype I]

theorem unit_det [CommRing K] (x y : I → K) :
    (1+vecMulVec x y).det = 1+x ⬝ᵥ y := by
  have he : vecMulVec x y = replicateCol Unit x * replicateRow Unit y := by
    ext i j
    simp [Matrix.mul_apply,vecMulVec_apply]
  rw [he,det_one_add_mul_comm,det_unique]
  simp [replicateRow_mul_replicateCol,dotProduct,mul_comm]

theorem second_det [CommRing K] (x : I → K) (t : K) :
    (1 + t • vecMulVec x x).det = 1 + t*(x ⬝ᵥ x) := by
  have e : t • vecMulVec x x = vecMulVec (t • x) x := by
    ext i j
    simp [vecMulVec_apply,mul_assoc]
  rw [e,unit_det]
  simp [dotProduct,mul_assoc,Finset.mul_sum]

theorem first_det [Field K] (x : I → K) {t : K} (ht : t ≠ 0) :
    (t • (1 : Matrix I I K) + vecMulVec x x).det * t =
      t^(Fintype.card I) * (t+x ⬝ᵥ x) := by
  have h : t • (1 : Matrix I I K) + vecMulVec x x =
      t • (1+t⁻¹ • vecMulVec x x) := by
    rw [smul_add,smul_smul,mul_inv_cancel₀ ht,one_smul]
  rw [h,det_smul,second_det,mul_assoc,add_mul,one_mul,mul_comm (t⁻¹ * _) t,
      ← mul_assoc t,mul_inv_cancel₀ ht,one_mul]

omit [DecidableEq I] in
theorem one_rank [Field K] (x : I → K) {i : I} (hi : x i ≠ 0) :
    (vecMulVec x x).rank = 1 := by
  have hu : (vecMulVec x x).submatrix (fun _ : Unit => i) (fun _ : Unit => i) =
      diagonal (fun _ => x i*x i) := by
    ext j k
    simp [vecMulVec_apply]
  have h := rank_submatrix_le (vecMulVec x x) (fun _ : Unit => i) (fun _ : Unit => i)
  classical
  rw [hu,rank_diagonal] at h
  have hb : (1:ℕ) ≤ (vecMulVec x x).rank := by simpa [hi] using h
  exact Nat.le_antisymm (rank_vecMulVec_le x x) hb

end
end V88.Paired
