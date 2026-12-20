module

public import Astra.SmallCover

/-!
# An example beyond exhaustive word enumeration

The 14-position certificate needs seven directions. The projective line
over the field of order eight suffices, giving 112 binary coordinates.
-/
@[expose] public section

namespace Astra.Hamming
open Finset

theorem exact112 :
    ∃ C : Finset (Word 112), Exact 2 C ∧ C.card ≤ 9 * 2^97 := by
  obtain ⟨C,cov,p⟩ := SmallCover.N14.scaled (v:=3) (n:=112)
    (by decide) (by decide) (by decide)
  refine ⟨C,cov,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show (0:ℕ) < 512*(2^3)^2 by decide)
  exact p.trans_eq (by decide)

theorem ball111 :
    ∃ C : Finset (Word 111), Covers 2 C ∧ C.card ≤ 9 * 2^96 :=
  shorterBall (n:=111) (r:=1) (m:=9*2^96) exact112

end Astra.Hamming
