module

public import Astra.LocalPairs

/-!
# An improvement for n congruent to two modulo three

Give each center a partner. In a chosen order, discard the part of a
sphere that its partner covers whenever the partner comes first. The
first witness of each word survives. Reverse the order and add the two
rounded inequalities. Each center then contributes one full and one
truncated sphere. Mutual partner choices are unnecessary.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {C : Finset (Word n)}

theorem roundedLower (mod3 : n%3 = 2) (S : Word n → Finset (Word n))
    (cov : ∀ x, ∃ y ∈ C, x ∈ S y) :
    (2*n+2)*2^n ≤ ∑ y ∈ C, roundedCost (S y) := by
  have one (x : Word n) : 2*n+2 ≤ ∑ y ∈ C, roundup (around x (S y)).card := by
    have sub : univ ⊆ C.biUnion (fun y => around x (S y)) := by
      intro i _
      obtain ⟨y,hy,hd⟩ := cov (toggle x i)
      exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
    have h := (card_le_card sub).trans card_biUnion_le
    rw [card_univ,Fintype.card_fin] at h
    apply roundMultiple _ (by decide : 2 < 3) (by omega)
    · apply dvd_sum
      intro y _
      exact dvd_mul_right _ _
    · apply (Nat.mul_le_mul_left 2 h).trans
      rw [mul_sum]
      apply sum_le_sum
      intro y _
      unfold roundup
      omega
  have total := sum_le_sum (s:=univ) (fun x _ => one x)
  rw [sum_const,card_univ,wordCard,smul_eq_mul,mul_comm (2^n),sum_comm] at total
  exact total

theorem exactTwoRounded (cov : Exact 2 C) (mod3 : n%3 = 2) :
    (2*n+2)*2^n ≤ (2*n*volume (n-2) 2 + n.choose 2 + 1)*C.card := by
  choose mate mem dist using cov
  let rank := Fintype.equivFin (Word n)
  let keep := fun y => rank y < rank (mate y)
  let S := fun y => if keep y then twoSphere y else twoSphere y \ twoSphere (mate y)
  let T := fun y => if keep y then twoSphere y \ twoSphere (mate y) else twoSphere y
  have some (x : Word n) : (C.filter fun y => x ∈ twoSphere y).Nonempty := by
    exact ⟨mate x,mem_filter.mpr ⟨mem x,mem_filter.mpr ⟨mem_univ _,dist x⟩⟩⟩
  have first : ∀ x, ∃ y ∈ C, x ∈ S y := by
    intro x
    obtain ⟨y,hy,least⟩ := exists_min_image _ rank (some x)
    obtain ⟨hy,hit⟩ := mem_filter.mp hy
    refine ⟨y,hy,?_⟩
    unfold S
    split
    · exact hit
    · rename_i h
      refine mem_sdiff.mpr ⟨hit,?_⟩
      intro hmate
      have le := least (mate y) (mem_filter.mpr ⟨mem y,hmate⟩)
      have eq := rank.injective (le_antisymm le (le_of_not_gt h))
      have d := dist y
      rw [←eq,hammingDist_self] at d
      contradiction
  have last : ∀ x, ∃ y ∈ C, x ∈ T y := by
    intro x
    obtain ⟨y,hy,greatest⟩ := exists_max_image _ rank (some x)
    obtain ⟨hy,hit⟩ := mem_filter.mp hy
    refine ⟨y,hy,?_⟩
    unfold T
    split
    · rename_i h
      exact mem_sdiff.mpr ⟨hit,fun hmate => (not_lt_of_ge
        (greatest (mate y) (mem_filter.mpr ⟨mem y,hmate⟩))) h⟩
    · exact hit
  have low := Nat.add_le_add (roundedLower mod3 S first) (roundedLower mod3 T last)
  rw [←sum_add_distrib] at low
  let factor := 2*n*volume (n-2) 2 + n.choose 2 + 1
  have each (y) (_ : y ∈ C) : roundedCost (S y) + roundedCost (T y) ≤ 2*factor := by
    unfold S T
    split
    · exact clipCost (by omega) mod3 (dist y)
    · rw [add_comm];exact clipCost (by omega) mod3 (dist y)
  have both := low.trans (sum_le_sum each)
  rw [sum_const,smul_eq_mul] at both
  change _ ≤ factor*C.card
  linarith only [both]

/-- At length 23 the density must exceed 1.1. -/
theorem twentyThreeFloor : (11:ℝ)/10 < exactDensity 2 23 := by
  obtain ⟨C,cov,sz⟩ := minimum_attained (exactUniv (show 2 ≤ 23 by decide))
  have p := exactTwoRounded cov (by decide)
  rw [sz] at p
  change 402653184 ≤ 10926 * minimumSize 23 (Exact 2) at p
  rw [exactDensity]
  have choose : Nat.choose 23 2 = 253 := by decide
  rw [choose]
  have b : (402653184:ℝ) ≤ 10926 * (minimumSize 23 (Exact 2):ℝ) := by exact_mod_cast p
  norm_num
  linarith only [b]

theorem exactTwoFiveHalves (np : 6 ≤ n) (mod3 : n%3 = 2) :
    1 + 5/(2*(n:ℝ)) ≤ exactDensity 2 n := by
  obtain ⟨C,cov,sz⟩ := minimum_attained (exactUniv (show 2 ≤ n by omega))
  have p := exactTwoRounded cov mod3
  rw [sz] at p
  let V := volume (n-2) 2
  let B := n.choose 2
  let f := 2*n*V+B+1
  have v : B+2 = V+n := by unfold B V; rw [twoVolume (by omega)];omega
  have b : B*2+n = n*n := by
    have hh := Nat.choose_succ_right_eq n 1
    rw [Nat.choose_one_right] at hh
    change B * 2 = _ at hh
    rw [hh,←Nat.mul_succ,show (n-1).succ = n by omega]
  have poly : (2*n+5)*f ≤ 2*n*(2*n+2)*B := by
    unfold f
    have sq := Nat.mul_le_mul_right (n+1) np
    nlinarith only [congrArg (fun z : ℕ => z * (2*n)*(2*n+5)) v,
      congrArg (fun z : ℕ => z * (2*n+5)) b,b, sq, np,
      congrArg (fun z : ℕ => z * n) b]
  have pos : 0 < f := by unfold f;omega
  let s := minimumSize n (Exact 2)
  have bd : (2*n+5)*2^n ≤ 2*n*B*s := by
    apply (Nat.le_of_mul_le_mul_left _ pos)
    calc
      _ = (2*n+5)*f*2^n := by ring
      _ ≤ 2*n*(2*n+2)*B*2^n := Nat.mul_le_mul_right _ poly
      _ = 2*n*B*((2*n+2)*2^n) := by ring
      _ ≤ 2*n*B*(f*s) := Nat.mul_le_mul_left _ p
      _ = _ := by ring
  have real : (2*(n:ℝ)+5)*2^n ≤ 2*n*(n.choose 2:ℝ)*(minimumSize n (Exact 2):ℝ) :=
    by exact_mod_cast bd
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [exactDensity]
  field_simp
  linarith only [real]

theorem noEarlyTenPercent (N : ℕ) (h : ∀ n ≥ N, exactDensity 2 n ≤ 11/10) : 24 ≤ N := by
  by_contra! h'
  exact twentyThreeFloor.not_ge (h 23 (by omega))

end
end Astra.Hamming
