module

public import Astra.RoundPairs
public import Astra.CoreClass

/-!
# Repeated coverage near a center

Each point hit by at least two surviving sets has at least three
neighbors at distance one from a center. At those neighbors the
rounding inequality has a positive correction. This correction feeds
the total amount of repeated coverage back into the lower bound.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {C : Finset (Word n)} {x y z : Word n}
  {S : Word n → Finset (Word n)}

def Near (C : Finset (Word n)) (x : Word n) : Prop :=
  ∃ y ∈ C, hammingDist x y=1

def repeated (C : Finset (Word n)) (S : Word n → Finset (Word n)) (x : Word n) : ℕ :=
  (C.filter (fun y => x ∈ S y)).card - 1

def Trimming (S : Word n → Finset (Word n)) : Prop :=
  ∀ y, S y=twoSphere y ∨ ∃ z, hammingDist y z=2 ∧ S y=twoSphere y \ twoSphere z

theorem Trimming.sub (clip : Trimming S) (y : Word n) : S y ⊆ twoSphere y := by
  rcases clip y with e|⟨z,_,e⟩
  · rw [e]
  · rw [e];exact sdiff_subset

theorem Trimming.extra (clip : Trimming S) (mod3 : n%3=2) (d : hammingDist x y=1) :
    2*(around x (S y)).card < roundup (around x (S y)).card := by
  have full : (around x (twoSphere y)).card = n-1 := by
    rw [around_one d,card_compl,Fintype.card_fin,show (difference y x).card=1 from d]
  unfold roundup
  rcases clip y with eq|⟨z,dist,eq⟩
  · rw [eq,full];omega
  rw [eq,around_sdiff,card_sdiff,inter_comm,full,around_one d]
  let A := difference y x
  let B := difference z x
  have ay : A.card=1 := d
  have bz : B.card=hammingDist x z := rfl
  have bn : B.card ≤ n := (card_le_univ B).trans_eq (Fintype.card_fin _)
  have pair : (A ∪ B).card = 2+(A ∩ B).card := differing x dist
  have ct := card_union_add_card_inter A B
  have le : (A ∩ B).card ≤ A.card := card_le_card inter_subset_left
  by_cases one : hammingDist x z = 1
  · rw [around_one one]
    have eq : (Aᶜ ∩ Bᶜ).card = n-(A ∪ B).card := by
      rw [show Aᶜ ∩ Bᶜ=(A ∪ B)ᶜ by ext;simp,card_compl,Fintype.card_fin]
    rw [eq]; omega
  · have three : hammingDist x z=3 := by omega
    rw [around_three three]
    have eq : (Aᶜ ∩ B).card=B.card-(A ∩ B).card := by
      rw [show Aᶜ ∩ B=B \ A by ext;simp [and_comm],card_sdiff]
    rw [eq];omega

theorem nearCount (clip : Trimming S) (rep : 0 < repeated C S x) :
    3 ≤ (univ.filter fun i => Near C (toggle x i)).card := by
  let T := C.filter fun y => x ∈ S y
  let N := univ.filter fun i => Near C (toggle x i)
  have size : 1 < T.card := by
    change 0 < T.card-1 at rep;omega
  have info (y) (hy : y ∈ T) : (difference x y).card=2 ∧ difference x y ⊆ N := by
    obtain ⟨mem,h⟩ := mem_filter.mp hy
    have d : hammingDist x y = 2 := (mem_filter.mp (clip.sub y h)).2
    refine ⟨(hammingDist_comm y x).trans d,?_⟩
    intro i hi
    have ne : x i ≠ y i := Ne.symm (mem_filter.mp hi).2
    have e := toggleDistance x y i
    simp only [d,ite_eq_left ne] at e
    exact mem_filter.mpr ⟨mem_univ _,y,mem,by omega⟩
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp size
  obtain ⟨a,u⟩ := info y hy
  obtain ⟨b,v⟩ := info z hz
  change 3 ≤ N.card
  by_contra! h
  have eq := (eq_of_subset_of_card_le u (by omega)).trans
    (eq_of_subset_of_card_le v (by omega)).symm
  exact ne (differenceInj x eq)

theorem nearRepeat (clip : Trimming S) (C : Finset (Word n)) :
    3 * ∑ x, repeated C S x ≤
      ∑ x, if Near C x then ∑ i, repeated C S (toggle x i) else 0 := by
  let e := repeated C S
  let cost := fun (x : Word n) i => if Near C x then e (toggle x i) else 0
  have back (i : Fin n) : (∑ x, cost x i) = ∑ x, if Near C (toggle x i) then e x else 0 := by
    have t := Equiv.sum_comp (Equiv.addRight (unitColumn i)) (fun x => cost x i)
    change (∑ x, cost (toggle x i) i) = _ at t
    rw [←t];simp [cost,toggleTwice]
  have front (x : Word n) :
      (if Near C x then ∑ i, e (toggle x i) else 0) = ∑ i, cost x i := by
    by_cases h : Near C x <;> simp [h,cost]
  change 3*∑ x, e x ≤ ∑ x, if Near C x then ∑ i, e (toggle x i) else 0
  simp_rw [front]
  rw [sum_comm]
  simp_rw [back]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro x _
  rw [←sum_filter,sum_const,smul_eq_mul]
  rcases Nat.eq_zero_or_pos (e x) with h|h
  · simp [h]
  exact Nat.mul_le_mul_right _ (nearCount clip h)

theorem survivorsCount (cov : ∀ x, ∃ y ∈ C, x ∈ S y) (x : Word n) :
    (C.filter (fun y => x ∈ S y)).card = 1+repeated C S x := by
  obtain ⟨y,hy,hit⟩ := cov x
  have p := card_pos.mpr (show (C.filter (fun y => x ∈ S y)).Nonempty from
    ⟨y,mem_filter.mpr ⟨hy,hit⟩⟩)
  unfold repeated
  omega

theorem repeatedAround (cov : ∀ x, ∃ y ∈ C, x ∈ S y) (x : Word n) :
    (∑ y ∈ C, (around x (S y)).card) = n + ∑ i, repeated C S (toggle x i) := by
  have h := sum_congr (s₁:=univ) rfl (fun i _ => survivorsCount cov (toggle x i))
  simp only [card_filter,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  simp only [around,card_filter]
  rw [sum_comm]
  exact h

theorem localRepeat (clip : Trimming S) (cov : ∀ x, ∃ y ∈ C, x ∈ S y)
    (mod3 : n%3=2) (x : Word n) :
    4*n+4 + 3*(if Near C x then ∑ i, repeated C S (toggle x i) else 0) ≤
      2*∑ y ∈ C, roundup (around x (S y)).card := by
  let f := fun y => (around x (S y)).card
  have le (y) (_ : y ∈ C) : 2*f y ≤ roundup (f y) := by unfold roundup;omega
  have div : 3 ∣ ∑ y ∈ C, roundup (f y) :=
    dvd_sum fun _ _ => dvd_mul_right _ _
  have aroundSum : (∑ y ∈ C, f y) = n+∑ i, repeated C S (toggle x i) := repeatedAround cov x
  change _ ≤ 2*∑ y ∈ C, roundup (f y)
  split
  · rename_i h
    obtain ⟨y,mem,d⟩ := h
    have lt := sum_lt_sum le (show ∃ y ∈ C, 2*f y < roundup (f y) from
      ⟨y,mem,clip.extra mod3 d⟩)
    rw [←mul_sum] at lt
    omega
  · have u := sum_le_sum le
    rw [←mul_sum] at u
    omega

theorem repeatLower (clip : Trimming S) (cov : ∀ x, ∃ y ∈ C, x ∈ S y) (mod3 : n%3=2) :
    (4*n-5)*2^n + 9*∑ y ∈ C,(S y).card ≤ 2*∑ y ∈ C, roundedCost (S y) := by
  have base := sum_le_sum (s:=univ) (fun x _ => localRepeat clip cov mod3 x)
  rw [sum_add_distrib,sum_const,card_univ,wordCard,smul_eq_mul,←mul_sum,←mul_sum,sum_comm] at base
  have e := incidenceSum (C:=C) S
  simp_rw [survivorsCount cov] at e
  rw [sum_add_distrib,sum_const,card_univ,wordCard,smul_eq_mul,mul_one] at e
  have sub : 4*n-5+5=4*n := by omega
  unfold roundedCost
  linarith only [base,e,nearRepeat clip C,congrArg (fun t => t*2^n) sub]

end
end Astra.Hamming
