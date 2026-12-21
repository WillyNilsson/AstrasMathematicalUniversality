module

public import Astra.Partition
public import Astra.TunedRate

/-!
# Partitions from the original tuning procedure

The binary parity and pair-check lift preserves an entire coloring.
This version keeps the explicit threshold for the logarithmic rate.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Astra.Alphabet
open scoped Classical
noncomputable section

variable {b n m u q s z p h t v w j : ℕ}

theorem Lines.partitionScale (line : Lines (prepLength j) q s h) (vp : 0 < v) (small : q ≤ 2^u)
    (enough : prepLength j ≤ 2^v)
    (fit : prepLength j*((((2^u-1)*h)+1)*2^v) ≤ n) :
    PartitionSize n (prepBase j*(q^s*2^v)) := by
  obtain ⟨P,A,G,_,_,_,_,_,_,order,_,size,⟨_,span⟩,f,r⟩ := line
  obtain ⟨L,field',fin',order',seen'⟩ := dyadicPalette v vp
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin (prepLength j)) (β:=L)
    (by simpa [order'] using enough)
  have cols := (binaryClosed u).shrink (A:=P) (by rw [order,wordCard];exact small)
  have openCols := (cols.lines span).openOne
  have col : TwoColors (prepLength j) (Word (4*j+3)) := by
    have seed : TwoColors (3*2^j-1+1) (Word (2*j+1)) := by
      rw [Nat.sub_add_cancel (by positivity : 0 < 3*2^j)]
      exact directColors j
    exact (seed.nest (by unfold prepLength;omega)).2
  apply (seedSize col).lift (openCols.product seen') (prodSpan r (slopeSpan e)) fit
  rw [Fintype.card_prod,size,Fintype.card_prod,order',mul_pow]
  ring

set_option exponentiation.threshold 500 in
theorem tunedPartition (jp : 13 ≤ j) (large : tuneThreshold j ≤ n) :
    ∃ B, 0 < B ∧ 2^j*(n+1) ≤ (2^j+1005)*B ∧ PartitionSize n B := by
  let z := 2^j
  have big : 8192 ≤ z := Nat.pow_le_pow_right (by decide : 0 < 2) jp
  have zp : 0 < z := by omega
  obtain ⟨q,r⟩ := rough_exists jp (rfl : z=2^j)
  obtain ⟨s,v,sp,vp,lo,hi⟩ := tuning r big rfl large
  have seed : prepLength j ≤ z^3 := by
    have e : 4*z^2+3*z ≤ 7*z^2 := by nlinarith
    rw [(prepDyadic (rfl : z=2^j)).2]
    exact e.trans (by rw [show z^3=z*z^2 by ring];exact Nat.mul_le_mul_right _ (by omega))
  obtain ⟨h,line,bd⟩ := roughLines r big (by omega : 0 < s) (seed.trans (Nat.pow_le_pow_right zp sp))
  have width := widthLoss r big rfl line bd
  have enough : prepLength j ≤ 2^v := by
    have hh : z^3=2^(3*j) := by unfold z;rw [mul_comm,pow_mul]
    exact seed.trans (hh.le.trans (Nat.pow_le_pow_right (by decide) vp.le))
  have qp := r.positive
  have eq : 2^(j*400)=z^400 := pow_mul 2 _ _
  have small : q ≤ 2^(j*400) := by rw [eq];exact r.size zp
  refine ⟨_,by unfold prepBase;positivity,hi,line.partitionScale (u:=j*400) (by omega) small
    enough ?_⟩
  rw [eq]
  apply Nat.le_of_mul_le_mul_left _ zp
  linarith only [lo,Nat.mul_le_mul_right (2^v) width]

end
end Astra.Hamming
