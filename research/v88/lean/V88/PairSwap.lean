import V88.PairDepth
import Mathlib.Tactic.FinCases

/-! The two permutations from Eto's Remark 7.14 attain the bound. -/
namespace V88.Pairing
open Matrix
noncomputable section

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {d : Γ}

def swap : Mat K := Matrix.of fun i j => if i = j then 0 else 1

theorem attained (h : v 2 ≤ d) :
    let p : B → K := ![1,0]
    let r : B → K := ![0,1]
    close v d (slice p r 1 swap) 1 ∧ close v d (slice r p 1 swap) 1 ∧
    close v d (slice p p 1 swap) 0 ∧ close v d (slice r r 1 swap) 0 := by
  dsimp only
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [slice,Fin.sum_univ_two,swap,Matrix.one_apply]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [slice,Fin.sum_univ_two,swap,Matrix.one_apply]
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [slice,Fin.sum_univ_two,swap,Matrix.one_apply,one_add_one_eq_two,h]

theorem exact_threshold (hd : d < 1) :
    (∃ (p q r s : B → K) (C D : Mat K),
      close v d (slice p q C D) 1 ∧ close v d (slice r s C D) 1 ∧
      close v d (slice p s C D) 0 ∧ close v d (slice r q C D) 0) ↔ v 2 ≤ d := by
  constructor
  · rintro ⟨p,q,r,s,C,D,h00,h11,h01,h10⟩
    exact precision v hd p q r s C D h00 h11 h01 h10
  · intro h
    exact ⟨![1,0],![0,1],![0,1],![1,0],1,swap,attained v h⟩

end
end V88.Pairing
