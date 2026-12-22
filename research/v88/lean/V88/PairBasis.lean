import V88.PairJoint
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Carry a change of basis on the extracted horizontal plane into the
two vertical block frames. All combinations use the same frames. -/
namespace V88.Pairing
open Matrix
noncomputable section

variable {K I : Type} [Field K] [DecidableEq I]

def frame (I : Type) [DecidableEq I] (a b c d : K) : Double I K :=
  fromBlocks (a • (1 : Matrix I I K)) (b • 1) (c • 1) (d • 1)

variable [Fintype I]

lemma frame_mul (a b c d e f g h : K) :
    frame I a b c d * frame I e f g h =
      frame I (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  simp only [frame,fromBlocks_multiply,Matrix.smul_mul,Matrix.one_mul,
    smul_smul,add_smul]

def basis (I : Type) [Fintype I] [DecidableEq I] (a b c d : K) (h : a*d-b*c ≠ 0) :
    (Double I K)ˣ :=
  let t := a*d-b*c
  Units.mkOfMulEqOne (frame I a b c d) (frame I (d/t) (-b/t) (-c/t) (a/t)) (by
    rw [frame_mul,show a * (d/t) + b * (-c/t) = 1 by
          apply Eq.trans _ (div_self h)
          unfold t
          ring,
        show a * (-b/t) + b * (a/t) = 0 by ring,
        show c * (d/t) + d * (-c/t) = 0 by ring,
        show c * (-b/t) + d * (a/t) = 1 by
          apply Eq.trans _ (div_self h)
          unfold t
          ring]
    simp only [frame,zero_smul,one_smul,fromBlocks_one])

def mix (a c : K) (A B : Matrix I I K) := a • A + c • B

theorem form_first (a b c d : K) (A B : Matrix I I K) :
    frame I a c b d * first A B * frame I a b c d =
      a • first (mix a c A B) (mix b d A B) + b • second (mix a c A B) (mix b d A B) := by
  simp only [frame,first,second,fromBlocks_multiply,fromBlocks_smul,fromBlocks_add,
    Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,mul_zero,
    smul_zero,zero_add,add_zero,mix]
  congr 1 <;> module

theorem form_second (a b c d : K) (A B : Matrix I I K) :
    frame I a c b d * second A B * frame I a b c d =
      c • first (mix a c A B) (mix b d A B) + d • second (mix a c A B) (mix b d A B) := by
  simp only [frame,first,second,fromBlocks_multiply,fromBlocks_smul,fromBlocks_add,
    Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,mul_zero,
    smul_zero,zero_add,add_zero,mix]
  congr 1 <;> module

end
end V88.Pairing
