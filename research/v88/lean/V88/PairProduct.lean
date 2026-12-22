import V88.PairRaw

/-! Explicit product with the binary sum of pairings. In bit order
00, 01, 10, 11 the slices are twice the first coordinate, swap, swap
and twice the last coordinate. -/
namespace V88.Pairing
open Matrix Finset
noncomputable section

variable {K Γ Z H I : Type} [Field K]

def productW (T : Z → H → Matrix I I K) : Z ⊕ Z → H ⊕ H → Double I K :=
  Sum.elim
    (fun z => Sum.elim
      (fun h => fromBlocks (T z h + T z h) 0 0 0)
      (fun h => fromBlocks 0 (T z h) (T z h) 0))
    (fun z => Sum.elim
      (fun h => fromBlocks 0 (T z h) (T z h) 0)
      (fun h => fromBlocks 0 0 0 (T z h + T z h)))

variable [Fintype H]

def feed (T : Z → H → Matrix I I K) (B : Matrix (Z ⊕ Z) (H ⊕ H) K) (p : H → H ⊕ H)
    (j : Z ⊕ Z) (z : Z) := ∑ h, B j (p h) • T z h

theorem on_second (T : Z → H → Matrix I I K) (B : Matrix (Z ⊕ Z) (H ⊕ H) K)
    (j x : Z ⊕ Z) :
    (∑ y, B j y • productW T x y) =
      raw_row (feed T B Sum.inl j) (feed T B Sum.inr j) x := by
  ext i l
  cases x <;> cases i <;> cases l <;>
    simp [Fintype.sum_sum_type,Matrix.sum_apply,Matrix.smul_apply,productW,
      raw_row,first,second,feed,mul_add,Finset.sum_add_distrib]

variable [Fintype I] [Fintype Z]

def localMaps (A : Double Z K) (B : Matrix (Z ⊕ Z) (H ⊕ H) K) (C D : Double I K)
    (T : Z ⊕ Z → H ⊕ H → Double I K) (i j : Z ⊕ Z) :=
  C * (∑ x, A i x • ∑ y, B j y • T x y) * D

variable [LinearOrderedCommGroupWithZero Γ] [DecidableEq I] [Nonempty I]
  [DecidableEq Z] [Nonempty Z]

/-- The arithmetic inequality with arbitrary tails and all four local
maps. On the fourth site the displayed matrix already acts on the right. -/
theorem binary_product (v : Valuation K Γ) {r : Γ} (hr : r < 1)
    (T : Z → H → Matrix I I K) (A : Double Z K)
    (B : Matrix (Z ⊕ Z) (H ⊕ H) K) (C D : Double I K)
    (hu : ∀ i j, size v (localMaps A B C D (productW T) i j - if i = j then 1 else 0) ≤ r) :
    v 8 ≤ r^2 := by
  apply obstruction v A C D (feed T B Sum.inl) (feed T B Sum.inr) hr
  intro i j
  simpa only [localMaps,on_second,raw] using hu i j

end
end V88.Pairing
