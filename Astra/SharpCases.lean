module

public import Astra.FaceTiling
public import Astra.PowerObstruction

/-!
# The complete equality case of the exact-two volume bound

There are exactly four lengths with an attainable equality, including
the degenerate length two. No classification of perfect codes or theorem
about exponential Diophantine equations is assumed.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n m : ℕ} {C : Finset (Word n)}

theorem exactTwoStrict (np : 8 ≤ n) (cov : Exact 2 C) :
    2^n < volume (n-2) 2 * C.card := by
  refine lt_of_le_of_ne (exactTwoVolumeFloor cov (by omega)) ?_
  intro eq
  have tight : Tight C := ⟨cov,eq.symm⟩
  have residue : n%3=1 := by
    have one : n%3≠0 := tight.notZeroMod np
    have two : n%3≠2 := tight.notTwoMod np
    omega
  obtain ⟨a,p⟩ := tight.forcesSquare np residue
  exact tight.notSquare np p

theorem suffixTight {D : Finset (Word m)} (h : Covers 2 D)
    (price : volume m 2 * D.card ≤ 2^m) : ∃ C : Finset (Word (m+2)), Tight C := by
  obtain ⟨C,cov,p⟩ := suffixCover h
  refine ⟨C,cov,le_antisymm ?_ (exactTwoVolumeFloor cov (by omega))⟩
  rw [Nat.add_sub_cancel,pow_add]
  linarith only [Nat.mul_le_mul_left (volume m 2) p,price]

theorem shortTight (p : m ≤ 2) : ∃ C : Finset (Word (m+2)), Tight C := by
  apply suffixTight (D:={0})
  · intro x
    have d : hammingDist x 0 ≤ m :=
      (card_le_univ (difference 0 x)).trans_eq (Fintype.card_fin m)
    exact ⟨0,mem_singleton_self _,d.trans p⟩
  · rw [card_singleton,mul_one]
    interval_cases m <;> decide

theorem exactTwoEquality (n : ℕ) :
    (∃ C : Finset (Word n), Exact 2 C ∧ volume (n-2) 2 * C.card = 2^n) ↔
      n=2 ∨ n=3 ∨ n=4 ∨ n=7 := by
  constructor
  · rintro ⟨C,cov,e⟩
    have upper : n < 8 := by
      by_contra! h
      exact (exactTwoStrict h cov).ne e.symm
    obtain ⟨c,_,d⟩ := cov 0
    have le : hammingDist 0 c ≤ n :=
      (card_le_univ (difference c 0)).trans_eq (Fintype.card_fin n)
    by_contra! ne
    have dvd : volume (n-2) 2 ∣ 2^n := ⟨_,e.symm⟩
    have small : n=5 ∨ n=6 := by omega
    rcases small with rfl|rfl <;> revert dvd <;> decide
  · rintro (rfl|rfl|rfl|rfl)
    · exact shortTight (m:=0) (by decide)
    · exact shortTight (m:=1) (by decide)
    · exact shortTight (m:=2) (by decide)
    · obtain ⟨C,cov,sz⟩ := minimum_attained (exactUniv (show 2 ≤ 7 by decide))
      exact ⟨C,cov,by rw [sz,exactTwoSeven];decide⟩

end
end Astra.Hamming
