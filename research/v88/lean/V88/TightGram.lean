import V88.TightFamily

/-! Any pair of additive observations on scalar entries. At infinity
use the conjugated embedding in the first position and the original
embedding in the second. -/
namespace V88.Tight
open Finset Match

variable {E J I R S : Type} [Fintype E] [Fintype J] [DecidableEq J] [Fintype I]
  [CommRing R] [CommRing S]

def unitRows (b : E → R) (p : E × J) (j : J) : R :=
  if p.2 = j then b p.1 else 0

def coord (L : R →+ S) (j : J) : (J → R) →+ S where
  toFun x := L (x j)
  map_zero' := L.map_zero
  map_add' _ _ := L.map_add _ _

omit [Fintype I] in
theorem diagonal (L M : R →+ S) (b : E → R) (j k : J) :
    (∑ p : E × J, coord L j (unitRows b p) * coord M k (unitRows b p)) =
      if j = k then (∑ e, L (b e) * M (b e)) else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases h : j = k
  · subst k
    simp [unitRows,coord,apply_ite,ite_mul]
  simp [unitRows,coord,apply_ite,ite_mul,h,Ne.symm h]

theorem scalar_gram (L M : R →+ S) (b : E → R) (z : I → E × J → ℤ)
    {n : ℕ} (v : Weights n) (w : Weights 1) (c : I → Bool) (j k : J) :
    let B := augmented v w (unitRows b) z c
    (∑ r, L (B r j) * M (B r k)) =
      if j = k then 28 * (n:S)^2 * (∑ i, ∑ e, (z i e:S)^2) *
        ∑ e, L (b e) * M (b e) else 0 := by
  have h := gram v w (unitRows b) z c (coord L j) (coord M k)
  rw [diagonal] at h
  split_ifs at h <;> simpa [*,coord] using h

end V88.Tight
