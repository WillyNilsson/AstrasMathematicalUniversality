import V88.PairEight
import Mathlib.Tactic.Abel

/-! Block identities for one binary factor with arbitrary tail slices. -/
namespace V88.Pairing
open Matrix
noncomputable section

abbrev Double (I K : Type) := Matrix (I ⊕ I) (I ⊕ I) K

variable {I K : Type} [Field K]

def first (A B : Matrix I I K) : Double I K := fromBlocks (A+A) B B 0
def second (A B : Matrix I I K) : Double I K := fromBlocks 0 A A (B+B)

variable [DecidableEq I]

def upper (I K : Type) [DecidableEq I] [Field K] : Double I K :=
  fromBlocks 0 1 0 0
def lower (I K : Type) [DecidableEq I] [Field K] : Double I K :=
  fromBlocks 0 0 1 0
def weight (I K : Type) [DecidableEq I] [Field K] : Double I K :=
  fromBlocks (1+1) 0 0 ((1+1)+(1+1)+(1+1))

theorem upper_ne [Nonempty I] : upper I K ≠ 0 := by
  intro h
  let i : I := Classical.arbitrary I
  have he := congrArg (fun M => M (Sum.inl i) (Sum.inr i)) h
  simp [upper] at he

omit [DecidableEq I] in
lemma times3 (A : Double I K) : (3:K) • A = A+A+A := by
  rw [show (3:K) = 1+1+1 by ring,add_smul,add_smul,one_smul]

variable [Fintype I]

theorem blocks_left (A B : Matrix I I K) :
    upper I K * second A B + (3:K) • (second A B * lower I K)
      = weight I K * first A B := by
  simp only [times3,upper,lower,second,weight,first,fromBlocks_multiply,fromBlocks_add,
    Matrix.add_mul,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
  congr 1
  abel

theorem blocks_right (A B : Matrix I I K) :
    (3:K) • (upper I K * second A B) + second A B * lower I K
      = first A B * weight I K := by
  simp only [times3,upper,lower,second,weight,first,fromBlocks_multiply,fromBlocks_add,
    Matrix.mul_add,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
  congr 1
  abel

end
end V88.Pairing
