module

public import Astra.Counting

/-!
# Puncturing binary exact-distance coverings

For r ≥ 0, the optimum at distance r+1 on n+1 bits is twice the optimum
for the two allowed distances r and r+1 on n bits. The forward direction
uses the smaller of the two parity classes. The reverse doubles each center.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n r : ℕ}

def AdjacentRadii (r : ℕ) {n : ℕ} (C : Finset (Word n)) : Prop :=
  ∀ x : Word n, ∃ y ∈ C, hammingDist x y = r ∨ hammingDist x y = r+1

def parity (x : Word n) : ZMod 2 := ∑ i, x i
def puncture (x : Word (n+1)) : Word n := fun i => x i.succ
def extendBit (z : ZMod 2) (x : Word n) : Word (n+1) := Fin.cons z x

theorem parityDiff (x y : Word n) :
    parity y = parity x + (hammingDist x y : ZMod 2) := by
  have two : ∀ a b : ZMod 2, b = a + ((if a ≠ b then 1 else 0 : ℕ) : ZMod 2) := by decide
  simp only [parity,hammingDist,card_filter,Nat.cast_sum,←sum_add_distrib]
  exact sum_congr rfl fun i _ => two _ _

theorem parityExtend (z : ZMod 2) (x : Word n) :
    parity (extendBit z x) = z + parity x := by
  simp [parity, Fin.sum_univ_succ, extendBit]

theorem distancePuncture (x y : Word (n+1)) :
    hammingDist x y = (if x 0 ≠ y 0 then 1 else 0) +
      hammingDist (puncture x) (puncture y) := by
  unfold hammingDist
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  rfl

@[simp] theorem punctureExtend (z : ZMod 2) (x : Word n) :
    puncture (extendBit z x) = x := by
  ext i
  simp [puncture, extendBit]

@[simp] theorem firstExtend (z : ZMod 2) (x : Word n) : extendBit z x 0 = z := by
  simp [extendBit]

theorem shortenExact {C : Finset (Word (n+1))} (cov : Exact (r+1) C) :
    ∃ D : Finset (Word n), AdjacentRadii r D ∧ 2 * D.card ≤ C.card := by
  let f : C → ZMod 2 := fun c => parity c.val
  obtain ⟨w, hw⟩ := cheapShift f {0}
  let S := univ.filter fun c : C => f c - w ∈ ({0} : Finset (ZMod 2))
  have small : S.card * 2 ≤ C.card := by
    rw [ZMod.card, Fintype.card_coe, card_singleton, mul_one] at hw
    convert hw using 3
    ext x
    simp [S]
  refine ⟨S.image (fun c => puncture c.val),?_,?_⟩
  · intro x
    let x' := extendBit (w - ((r+1:ℕ) : ZMod 2) - parity x) x
    obtain ⟨y,hy,hd⟩ := cov x'
    have h : parity y = w := by
      rw [parityDiff x' y,hd]
      simp only [x',parityExtend,sub_add_cancel]
    have hs : (⟨y,hy⟩ : C) ∈ S := mem_filter.mpr ⟨mem_univ _, by simp [f,h]⟩
    refine ⟨puncture y, mem_image_of_mem (fun c : C => puncture c.val) hs,?_⟩
    rw [distancePuncture] at hd
    simp only [x',punctureExtend] at hd
    split at hd <;> omega
  · rw [mul_comm]
    exact (Nat.mul_le_mul_right _ card_image_le).trans small

theorem doubleAdjacent {D : Finset (Word n)} (cov : AdjacentRadii r D) :
    ∃ C : Finset (Word (n+1)), Exact (r+1) C ∧ C.card ≤ 2 * D.card := by
  let f : ZMod 2 × Word n → Word (n+1) := fun p => extendBit p.1 p.2
  refine ⟨(univ ×ˢ D).image f,?_,card_image_le.trans_eq (by simp [ZMod.card])⟩
  intro x
  obtain ⟨y,hy,h⟩ := cov (puncture x)
  rcases h with d | d
  · let z := x 0 + 1
    have ne : x 0 ≠ z := by simp [z]
    refine ⟨extendBit z y, mem_image.mpr ⟨(z,y),mem_product.mpr ⟨mem_univ z,hy⟩,rfl⟩,?_⟩
    rw [distancePuncture]
    simp [ne,d,Nat.add_comm]
  · refine ⟨extendBit (x 0) y, mem_image.mpr ⟨(x 0,y),mem_product.mpr ⟨mem_univ (x 0),hy⟩,rfl⟩,?_⟩
    rw [distancePuncture]
    simp [d]

theorem adjacentOptimum (n r : ℕ) :
    minimumSize (n+1) (Exact (r+1)) = 2 * minimumSize n (AdjacentRadii r) := by
  by_cases ex : ∃ C : Finset (Word (n+1)), Exact (r+1) C
  · obtain ⟨C,cov,c⟩ := minimum_attained ex.choose_spec
    obtain ⟨D,covD,d⟩ := shortenExact cov
    obtain ⟨D',covD',d'⟩ := minimum_attained covD
    obtain ⟨C',covC',c'⟩ := doubleAdjacent covD'
    exact le_antisymm ((minimum_le covC').trans (c'.trans_eq (by rw [d'])))
      ((Nat.mul_le_mul_left 2 (minimum_le covD)).trans (d.trans_eq c))
  · have no : ∀ D : Finset (Word n), ¬ AdjacentRadii r D := by
      intro D hd
      obtain ⟨C,cov,_⟩ := doubleAdjacent hd
      exact ex ⟨C,cov⟩
    push Not at ex
    simp [minimumSize, ex,no]

theorem shorterBall {m : ℕ} (cov : ∃ C : Finset (Word (n+1)), Exact (r+1) C ∧ C.card ≤ 2*m) :
    ∃ D : Finset (Word n), Covers (r+1) D ∧ D.card ≤ m := by
  obtain ⟨C,c,h⟩ := cov
  obtain ⟨D,d,p⟩ := shortenExact c
  refine ⟨D,?_,by omega⟩
  intro x
  obtain ⟨y,h',hd⟩ := d x
  exact ⟨y,h',by omega⟩

end
end Astra.Hamming
