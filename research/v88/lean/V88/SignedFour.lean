import V88.SmithFour
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! A direct integral change of basis for every four-by-four cut.
No division by the prime or either of the two marks is used. -/
namespace V88.SixPoint
open Matrix
noncomputable section

variable {K : Type} [CommRing K]

abbrev Mat (R : Type) := Matrix (Fin 4) (Fin 4) R

def frame (m x y : K) : Mat K :=
  !![0,0,0,m; 0,x,y,0; 0,y,x,0; m,0,0,0]

def rowOp (x y u v : K) : Mat K :=
  !![0,u,v,0; 1,0,0,0; 0,0,0,1; 0,y,-x,0]

def colOp (t : K) : Mat K :=
  !![0,0,1,0; 1,0,0,-t; 0,0,0,1; 0,1,0,0]

theorem reduce_frame {m x y u v : K}
    (unit : u*x + v*y = 1) (balance : m+x+y=0) :
    rowOp x y u v * frame m x y * colOp (u*y+v*x) = smith m (x-y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rowOp,frame,colOp,smith,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals first
    | exact unit
    | ring1
    | linear_combination -(u*y+v*x)*unit
    | linear_combination -(x-y)*balance

theorem det_frame (m x y : K) :
    (frame m x y).det = -(m^2)*(x^2-y^2) := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ,frame,det_fin_three,Fin.succAbove]
  ring

theorem det_row (x y u v : K) :
    (rowOp x y u v).det = -(u*x+v*y) := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ,rowOp,det_fin_three,Fin.succAbove]
  ring

theorem det_col (t : K) : (colOp t).det = -1 := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ,colOp,det_fin_three,Fin.succAbove]

theorem frame_det {m x y : K} (balance : m+x+y=0) :
    (frame m x y).det = (smith m (x-y)).det := by
  rw [det_frame,smith_det]
  linear_combination -(m^2)*(x-y)*balance

theorem frame_rank {L : Type} [Field L] {m x y : L}
    (unit : IsCoprime x y) (balance : m+x+y=0) :
    (frame m x y).rank = (smith m (x-y)).rank := by
  obtain ⟨u,v,he⟩ := unit
  rw [← reduce_frame he balance,rank_mul_eq_left_of_det_ne_zero _ _
    (by rw [det_col]; exact neg_ne_zero.mpr one_ne_zero),
    rank_mul_eq_right_of_det_ne_zero _ _ (by rw [det_row,he]; exact neg_ne_zero.mpr one_ne_zero)]

end
end V88.SixPoint
