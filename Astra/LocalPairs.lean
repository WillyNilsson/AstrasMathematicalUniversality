module

public import Astra.Overlap

/-!
# Rounding in the presence of a mandatory partner

For a fixed pair of centers y, z at distance two, compare their full
and truncated neighborhoods on the n neighbors of a word x. The test
used below rounds two thirds of each contribution to an integer.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {x y z : Word n}

def around (x : Word n) (S : Finset (Word n)) : Finset (Fin n) :=
  univ.filter (fun i => toggle x i ∈ S)

theorem around_total (S : Finset (Word n)) :
    ∑ x, (around x S).card = n*S.card := by
  simp only [around,card_filter]
  rw [sum_comm]
  have each (i : Fin n) : (∑ x, if toggle x i ∈ S then 1 else 0 : ℕ) = S.card := by
    calc
      _ = ∑ y, if y ∈ S then 1 else 0 :=
        Equiv.sum_comp (Equiv.addRight (unitColumn i)) (fun y => if y ∈ S then 1 else (0:ℕ))
      _ = _ := by simp
  simp only [each,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem around_inter (x : Word n) (S T : Finset (Word n)) :
    around x (S ∩ T) = around x S ∩ around x T := by
  ext i
  simp [around]

theorem around_sdiff (x : Word n) (S T : Finset (Word n)) :
    around x (S \ T) = around x S \ around x T := by
  ext i
  simp [around]

theorem around_one (h : hammingDist x y = 1) :
    around x (twoSphere y) = (difference y x)ᶜ := by
  ext i
  have d := toggleDistance x y i
  simp only [around,twoSphere,mem_filter,mem_univ,true_and,mem_compl,difference,not_not]
  split_ifs at d <;> simp_all

theorem around_three (h : hammingDist x y = 3) :
    around x (twoSphere y) = difference y x := by
  ext i
  have d := toggleDistance x y i
  simp only [around,twoSphere,mem_filter,mem_univ,true_and,difference]
  split_ifs at d <;> simp_all

theorem around_other (h : hammingDist x y ≠ 1) (k : hammingDist x y ≠ 3) :
    around x (twoSphere y) = ∅ := by
  ext i
  have d := toggleDistance x y i
  simp [around,twoSphere]
  split_ifs at d <;> omega

theorem differing (x : Word n) (dist : hammingDist y z = 2) :
    (difference y x ∪ difference z x).card = 2 + (difference y x ∩ difference z x).card := by
  let A := difference y x
  let B := difference z x
  have one : ∀ a b c : ZMod 2, (a ≠ c ∨ a ≠ b) ∧ ¬(a ≠ c ∧ a ≠ b) ↔ b ≠ c := by decide
  have eq : (A ∪ B) \ (A ∩ B) = difference z y := by
    ext i
    simp only [A,B,mem_sdiff,mem_union,mem_inter,difference,mem_filter,mem_univ,true_and]
    exact one (x i) (z i) (y i) |>.trans ne_comm
  have sub : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  have h := card_sdiff_add_card_eq_card sub
  rw [eq,show (difference z y).card=2 from dist] at h
  exact h.symm

def roundup (k : ℕ) := 3*((2*k+2)/3)

/-- The last term on the left corrects the case of two distance-one witnesses. -/
theorem clippedAt (mod3 : n%3 = 2) (dist : hammingDist y z = 2) (x : Word n) :
    let a := (around x (twoSphere y)).card
    let b := (around x (twoSphere y \ twoSphere z)).card
    let c := (around x (twoSphere y ∩ twoSphere z)).card
    2*(roundup a + roundup b) + 3*c +
        (n-2)*(if hammingDist x y = 1 ∧ hammingDist x z = 1 then 1 else 0) ≤
      8*a + 4*(if hammingDist x y = 1 then 1 else 0) := by
  dsimp only
  rw [around_sdiff,around_inter,card_sdiff,inter_comm (around x (twoSphere z))]
  let A := difference y x
  let B := difference z x
  have ay : A.card = hammingDist x y := rfl
  have bz : B.card = hammingDist x z := rfl
  have ea : (A ∪ B).card = 2 + (A ∩ B).card := differing x dist
  have ct := card_union_add_card_inter A B
  have le : (A ∩ B).card ≤ A.card := card_le_card inter_subset_left
  have bound : (A ∪ B).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have f : (Aᶜ ∩ B).card = B.card - (A ∩ B).card := by
    rw [show Aᶜ ∩ B = B \ A by ext i; simp [and_comm],card_sdiff]
  have g : (A ∩ Bᶜ).card = A.card - (A ∩ B).card := by
    rw [show A ∩ Bᶜ = A \ B by ext i; simp,card_sdiff,inter_comm]
  have l : (Aᶜ ∩ Bᶜ).card = n - (A ∪ B).card := by
    rw [show Aᶜ ∩ Bᶜ = (A ∪ B)ᶜ by ext i; simp,card_compl,Fintype.card_fin]
  have yd : (difference y x).card = hammingDist x y := rfl
  unfold roundup
  by_cases a1 : hammingDist x y = 1
  · rw [around_one a1,ite_eq_left a1]
    by_cases b1 : hammingDist x z = 1
    · rw [around_one b1,ite_eq_left ⟨a1,b1⟩,mul_one,mul_one,l,card_compl,Fintype.card_fin,yd,a1]
      omega
    · have b3 : hammingDist x z = 3 := by omega
      rw [around_three b3,ite_eq_right (by simp [b1]),mul_zero,mul_one,f,card_compl,Fintype.card_fin,yd,a1]
      omega
  rw [ite_eq_right a1,ite_eq_right (by simp [a1]),mul_zero,mul_zero]
  by_cases a3 : hammingDist x y = 3
  · rw [around_three a3,yd,a3]
    by_cases b1 : hammingDist x z = 1
    · rw [around_one b1,g];omega
    by_cases b3 : hammingDist x z = 3
    · have h : (A ∩ B).card = 2 := by omega
      rw [around_three b3,h]
    · rw [around_other b1 b3,inter_empty,card_empty]
  · rw [around_other a1 a3,empty_inter,card_empty]

theorem commonOne (dist : hammingDist y z = 2) :
    2 ≤ (univ.filter fun x => hammingDist x y = 1 ∧ hammingDist x z = 1).card := by
  let A := difference z y
  have sz : A.card = 2 := dist
  apply sz.ge.trans
  refine card_le_card_of_injOn (toggle y) ?_ ?_
  · intro i hi
    have ne : y i ≠ z i := (mem_filter.mp hi).2
    have a := toggleDistance y y i
    have b := toggleDistance y z i
    simp at a
    simp [dist,ne] at b
    exact mem_filter.mpr ⟨mem_univ _,a,by omega⟩
  · intro i _ j _ eq
    by_contra ne
    have h := congrFun eq i
    simp [toggle,unitColumn,Ne.symm ne] at h

def roundedCost (S : Finset (Word n)) := ∑ x, roundup (around x S).card

theorem clipCost (np : 2 ≤ n) (mod3 : n%3 = 2) (dist : hammingDist y z = 2) :
    roundedCost (twoSphere y) + roundedCost (twoSphere y \ twoSphere z) ≤
      2*(2*n*volume (n-2) 2 + n.choose 2 + 1) := by
  have h := sum_le_sum (s:=univ) (fun x _ => clippedAt mod3 dist x)
  simp only [sum_add_distrib,←mul_sum,around_total] at h
  have a : ∑ x, (if hammingDist x y = 1 then 1 else 0 : ℕ) ≤ n := by
    rw [←card_filter]
    simpa using sphereCap y 1
  have b : 2 ≤ ∑ x, (if hammingDist x y = 1 ∧ hammingDist x z = 1 then 1 else 0 : ℕ) := by
    rw [←card_filter];exact commonOne dist
  have cap : (twoSphere y).card ≤ n.choose 2 := sphereCap y 2
  have eq := Nat.choose_succ_right_eq n 1
  rw [Nat.choose_one_right,show n-1 = n-2+1 by omega] at eq
  change n.choose 2 * 2 = _ at eq
  have big := Nat.mul_le_mul_left n (overlapCount dist)
  have size := twoVolume np
  have pos := Nat.mul_le_mul_left (n-2) b
  have price := Nat.mul_le_mul_left n cap
  have hh := Nat.mul_le_mul_left n size.le
  unfold roundedCost
  linarith only [h,pos,price,big,hh,eq,a,show n-2+2=n by omega]

end
end Astra.Hamming
