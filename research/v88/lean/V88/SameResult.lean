import V88.SameSchedule

/-! From k linear transfer conditions to a single array passing
all polynomial tests through degree k within the indicated limits. -/
namespace V88.Repeat
open Finset Ascent ReadRank
noncomputable section

variable {X : Type} [Fintype X] {n T B L : ℕ}

theorem simultaneous (D : X → ℤ) (U : Fin n → X → ℤ)
    (tiny : ∀ x, |D x| ≤ 1) {x : X} (one : D x = 1)
    (pl : 0 < L) (pb : 0 < B) (hn : n ≤ 2^B) (ht : T ≤ 2^B) (hm : n^n*T ≤ 2^B)
    (fit : ∀ i y, |U i y| ≤ sizes L B i)
    (step : ∀ i, transfers (U i) D (2^(B*(L+1)^i.val))) :
    let S := sample T (2^bits L B n) U
    (∀ y, |S y| ≤ ((2^(multiplier n*bits L B n):ℕ):ℤ)) ∧
    ∀ p : Coeff X n, (∀ i, mass (p i) ≤ T) →
      evaluate p S = 0 → evaluate p D = 0 := by
  let A := bits L B n
  have large : B ≤ A := by
    refine le_trans (Nat.le_mul_of_pos_left B pl) ?_
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) large
  constructor
  · intro y
    have hi (i : Fin n) (w : X) : |U i w| ≤ ((2^A:ℕ):ℤ) :=
      (fit i w).trans (by exact_mod_cast size_top L B i)
    refine (height (T := T) U hi y).trans ?_
    exact_mod_cast budget (pb.trans_le large) (hn.trans bound) (hm.trans bound)
      (ht.trans bound) (le_refl (2^A))
  · refine all D U (sizes L B) tiny one fit (size_top L B) ?_
    intro i h small
    apply step i h
    refine small.trans ?_
    exact_mod_cast (Nat.mul_le_mul_right (prior (sizes L B) i) hm).trans_eq (subtotal L B i)

end
end V88.Repeat
