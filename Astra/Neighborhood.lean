module

public import Astra.Inflate
public import Astra.Limits

/-!
# Neighborhood counts for lower bounds on the excess

Count incidences with the n one-bit neighbors of a word. We retain
the integer counts so that rounding can be done at each word before
summing. The ordinary-ball argument is the binary van Wee inequality.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n r : ℕ} {C : Finset (Word n)}

def toggle (x : Word n) (i : Fin n) : Word n := x + unitColumn i

theorem toggleDistance (x y : Word n) (i : Fin n) :
    hammingDist (toggle x i) y + (if x i ≠ y i then 1 else 0) =
      hammingDist x y + (if x i ≠ y i then 0 else 1) := by
  let f := fun j => if toggle x i j ≠ y j then 1 else 0
  let g := fun j => if x j ≠ y j then 1 else 0
  have off : ∑ j ∈ univ.erase i, f j = ∑ j ∈ univ.erase i, g j := by
    refine sum_congr rfl fun j hj => ?_
    have ne := (mem_erase.mp hj).1.symm
    simp [f,g,toggle,unitColumn,ne]
  have binaryFlip : ∀ a b : ZMod 2, (if a+1 ≠ b then 1 else 0 : ℕ) =
      if a ≠ b then 0 else 1 := by decide
  have on : f i = if x i ≠ y i then 0 else 1 := by
    simpa [f,toggle,unitColumn] using binaryFlip (x i) (y i)
  unfold hammingDist
  rw [card_filter,card_filter]
  change (∑ j, f j) + g i = (∑ j, g j) + _
  rw [←sum_erase_add _ f (mem_univ i),←sum_erase_add _ g (mem_univ i),off,on]
  omega

def hits (p : ℕ → Prop) (x y : Word n) :=
  (univ.filter fun i => p (hammingDist (toggle x i) y)).card

theorem hits_count (p : ℕ → Prop) (x y : Word n) :
    hits p x y = (if p (hammingDist x y - 1) then hammingDist x y else 0) +
      (if p (hammingDist x y + 1) then n - hammingDist x y else 0) := by
  let f := fun i => p (hammingDist (toggle x i) y)
  let a := fun i => x i ≠ y i
  have left : ((univ.filter f).filter a) =
      if p (hammingDist x y - 1) then univ.filter a else ∅ := by
    ext i
    by_cases h : x i ≠ y i
    · have eq := toggleDistance x y i
      simp only [ite_eq_left h,add_zero] at eq
      have hd : hammingDist (toggle x i) y = hammingDist x y - 1 := by omega
      split <;> simp_all [f,a]
    · split <;> simp [a,h]
  have right : ((univ.filter f).filter (fun i => ¬a i)) =
      if p (hammingDist x y + 1) then univ.filter (fun i => ¬a i) else ∅ := by
    ext i
    by_cases h : x i ≠ y i
    · split <;> simp [a,h]
    · have eq := toggleDistance x y i
      simp only [ite_eq_right h,add_zero] at eq
      push Not at h
      split <;> simp_all [f,a]
  have mismatch : (univ.filter a).card = hammingDist x y := rfl
  have same : (univ.filter fun i => ¬a i).card = n - hammingDist x y := by
    have e := card_filter_add_card_filter_not (s:=univ) a
    rw [mismatch,card_univ,Fintype.card_fin] at e
    omega
  change (univ.filter f).card = _
  rw [←card_filter_add_card_filter_not a,left,right]
  split <;> split <;> simp only [same,mismatch,card_empty]

theorem hits_local {p : ℕ → Prop} (cov : ∀ x, ∃ y ∈ C, p (hammingDist x y))
    (x : Word n) : n ≤ ∑ y ∈ C, hits p x y := by
  let f := fun y => univ.filter fun i => p (hammingDist (toggle x i) y)
  have sub : univ ⊆ C.biUnion f := by
    intro i _
    obtain ⟨y,hy,hd⟩ := cov (toggle x i)
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  have h := (card_le_card sub).trans card_biUnion_le
  rw [card_univ,Fintype.card_fin] at h
  exact h

theorem hits_total {p : ℕ → Prop} {V : ℕ}
    (cap : ∀ y : Word n, (univ.filter fun x => p (hammingDist x y)).card ≤ V) :
    (∑ x, ∑ y ∈ C, hits p x y) ≤ n*C.card*V := by
  have one (y : Word n) (i : Fin n) :
      (univ.filter fun x => p (hammingDist (toggle x i) y)).card ≤ V := by
    refine le_trans ?_ (cap y)
    refine card_le_card_of_injOn (fun x => toggle x i) (fun x h => ?_) ?_
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    · exact fun _ _ _ _ he => add_right_cancel he
  rw [sum_comm]
  calc
    _ ≤ ∑ _y ∈ C, n*V := by
      apply sum_le_sum
      intro y _
      unfold hits
      simp only [card_filter]
      rw [sum_comm]
      apply le_trans _ (show (∑ _i : Fin n, V) ≤ n*V by simp)
      apply sum_le_sum
      intro i _
      rw [←card_filter]
      exact one y i
    _ = _ := by rw [sum_const,smul_eq_mul];ring

theorem sphereCap (y : Word n) (r : ℕ) :
    (univ.filter fun x => hammingDist x y = r).card ≤ n.choose r := by
  let D := (univ : Finset (Fin n)).powersetCard r
  have sz : D.card = n.choose r := by simp [D]
  rw [←sz]
  exact card_le_card_of_injOn (difference y) (fun _ h =>
    mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp h).2⟩) (differenceInj y).injOn

theorem ballCap (y : Word n) (r : ℕ) :
    (univ.filter fun x => hammingDist x y ≤ r).card ≤ volume n r := by
  let D := (range (r+1)).biUnion fun i => (univ : Finset (Fin n)).powersetCard i
  have sz : D.card ≤ volume n r := card_biUnion_le.trans_eq (by simp [volume])
  apply le_trans _ sz
  apply card_le_card_of_injOn (difference y) _ (differenceInj y).injOn
  intro x hx
  exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2),
    mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩

end
end Astra.Hamming
