module

public import Astra.FaceIdentity
public import Astra.PrepPrices

/-!
# Tilings on the two parity classes

For a fixed word, the contributions of pairs to the one-bit neighborhood
sum to twice the length. Unless one partner is at distance one or both
are at distance three, a contribution is divisible by three. This forces
coverage of the opposite parity by the corresponding square faces.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {x y z : Word n} {C : Finset (Word n)}

theorem aroundPair (miss : ¬ Wide x y z) :
    3 ∣ (around x (paired y z)).card := by
  unfold Wide at miss
  have a : hammingDist x y ≠ 1 := by tauto
  have b : hammingDist x z ≠ 1 := by tauto
  have eq : around x (paired y z) = around x (twoSphere y) ∪ around x (twoSphere z) := by
    ext i
    simp [paired,around]
  rw [eq]
  by_cases a3 : hammingDist x y = 3
  · have b3 : hammingDist x z ≠ 3 := by tauto
    rw [around_other b b3,union_empty,around_three a3,show (difference y x).card=3 from a3]
  rw [around_other a a3,empty_union]
  by_cases b3 : hammingDist x z = 3
  · rw [around_three b3,show (difference z x).card=3 from b3]
  · rw [around_other b b3,card_empty];simp

theorem Tight.wideCount (h : Tight C) (np : 5 ≤ n) (mod3 : n%3 = 1)
    {p : Word n → Word n} (mem : ∀ u, p u ∈ C) (dist : ∀ u, hammingDist u (p u)=2)
    (x : Word n) : 2 ≤ (C.filter fun y => Wide x y (p y)).card := by
  have sum : (∑ y ∈ C, (around x (paired y (p y))).card) = 2*n := by
    simp only [around,card_filter]
    rw [sum_comm]
    have each (i : Fin n) : (∑ y ∈ C, if toggle x i ∈ paired y (p y) then 1 else 0 : ℕ) = 2 :=
      by rw [←card_filter];exact h.partition np mem dist _
    simp only [each,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
  have some : ∃ y ∈ C, Wide x y (p y) := by
    by_contra! no
    have div : 3 ∣ ∑ y ∈ C, (around x (paired y (p y))).card :=
      dvd_sum (fun y hy => aroundPair (no y hy))
    rw [sum] at div
    omega
  obtain ⟨y,hy,wide⟩ := some
  have eq : p (p y)=y := h.oneMate np (mem y) (mem (p y)) hy (dist _) (by
    rw [hammingDist_comm];exact dist y)
  have ne : y ≠ p y := by
    intro same
    have d := dist y
    rw [←same,hammingDist_self] at d
    contradiction
  have other : Wide x (p y) (p (p y)) := by
    rw [eq];unfold Wide at *;tauto
  have sub : {y,p y} ⊆ C.filter (fun v => Wide x v (p v)) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact mem_filter.mpr ⟨hy,wide⟩
    · exact mem_filter.mpr ⟨mem y,other⟩
  exact (card_pair ne).symm.le.trans (card_le_card sub)

theorem cubeP_sum (C : Finset (Word n)) (F : Word n → Word n → ℤ) :
    cubeP (∑ y ∈ C, F y) = ∑ y ∈ C, cubeP (F y) := by
  induction C using Finset.induction_on with
  | empty => simp only [sum_empty];funext x;simp [cubeP,cubeA]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,cubeP_add,ih]

theorem totalA (f : Word n → ℤ) : ∑ x, cubeA f x = (n:ℤ)*∑ x, f x := by
  unfold cubeA
  rw [sum_comm]
  have each (i : Fin n) : ∑ x, f (toggle x i) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addRight (unitColumn i)) f
  simp only [each,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem totalCorner (i : Fin n) (y z : Word n) : ∑ x, corner i y z x = 4 := by
  have each (y : Word n) : (∑ x, deltaCube y x) = 1 := by
    simp [deltaCube,hammingDist_eq_zero]
  have shift (y : Word n) : ∑ x, rotate i (deltaCube y) x = 1 :=
    (Equiv.sum_comp (Equiv.addRight (unitColumn i)) (deltaCube y)).trans (each _)
  simp only [corner,Pi.add_apply,sum_add_distrib,each,shift]
  norm_num

theorem Tight.forcesSquare (h : Tight C) (np : 8 ≤ n) (mod3 : n%3 = 1) :
    ∃ a : ℕ, n=a^2+3 := by
  choose p mem dist using h.1
  have coord (y) : ∃ i, y i ≠ p y i := by
    by_contra! all
    have d := dist y
    have e : y=p y := funext all
    rw [←e,hammingDist_self] at d
    contradiction
  choose i diff using coord
  let F := fun y => corner (i y) y (p y)
  let H := ∑ y ∈ C, F y
  have low (x : Word n) : (8:ℤ) ≤ cubeP H x := by
    have a := h.partition (by omega) mem dist x
    have b := h.wideCount (by omega) mod3 mem dist x
    have each (y) : cubeP (F y) x =
        2*(if x ∈ paired y (p y) then 1 else 0) + 2*(if Wide x y (p y) then 1 else 0) :=
      cornerRule (dist _) (diff _) _
    unfold H
    rw [cubeP_sum,Finset.sum_apply]
    simp only [each,sum_add_distrib,←mul_sum,sum_boole]
    omega
  have total : ∑ x, H x = 4*C.card := by
    simp only [H,Finset.sum_apply]
    rw [sum_comm]
    simp only [F,totalCorner,sum_const,nsmul_eq_mul,mul_comm]
  have dv : 2*(volume (n-2) 2:ℤ) = (n:ℤ)*n - 3*n + 4 := by
    have t : 2*(n.choose 2:ℤ)+n = (n:ℤ)*n := by exact_mod_cast sphereDouble n
    rw [twoVolume (by omega),Nat.cast_add,Nat.cast_sub (by omega : 2 ≤ n)] at t
    push_cast at t
    linarith
  have price : (volume (n-2) 2:ℤ)*C.card = (2:ℤ)^n := by exact_mod_cast h.2
  have sum : (∑ x, cubeP H x) = ∑ _x : Word n, (8:ℤ) := by
    simp only [cubeP,sum_add_distrib,sum_sub_distrib,←mul_sum,totalA,total,sum_const,card_univ,
      wordCard,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    linarith only [congrArg (· * (C.card:ℤ)) dv,price]
  apply cubeSquareOfConstant np H
  intro x
  refine le_antisymm ?_ (low _)
  by_contra! more
  have gt := sum_lt_sum (s:=univ) (fun u _ => low u) ⟨x,mem_univ _,more⟩
  exact gt.ne sum.symm

end
end Astra.Hamming
