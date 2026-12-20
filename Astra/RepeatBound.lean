module

public import Astra.Repeated
public import Astra.PrepPrices

/-!
# A lower bound including repeated coverage after trimming

An arbitrary partner for each center suffices. The two possible
orders of the centers give each center one full and one trimmed
sphere. The nine units credited to a repeated point can be deducted
before applying the intersection bound.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {C : Finset (Word n)} {x y z : Word n}

theorem adjustedPair (large : 3 ≤ n) (mod3 : n%3=2) (dist : hammingDist y z=2) :
    2*(roundedCost (twoSphere y) + roundedCost (twoSphere y \ twoSphere z)) ≤
      2*((4*n-9)*volume (n-2) 2+2*(n.choose 2+1)) +
        9*((twoSphere y).card+(twoSphere y \ twoSphere z).card) := by
  have h := sum_le_sum (s:=univ) (fun x _ => clippedAt mod3 dist x)
  simp only [sum_add_distrib,←mul_sum,around_total] at h
  have a : ∑ x, (if hammingDist x y = 1 then 1 else 0 : ℕ) ≤ n := by
    rw [←card_filter]
    simpa using sphereCap y 1
  have b : 2 ≤ ∑ x, (if hammingDist x y = 1 ∧ hammingDist x z = 1 then 1 else 0 : ℕ) := by
    rw [←card_filter];exact commonOne dist
  have cap : (twoSphere y).card ≤ n.choose 2 := sphereCap y 2
  have sub : twoSphere y ∩ twoSphere z ⊆ twoSphere y := inter_subset_left
  have size := card_sdiff_add_card_eq_card sub
  rw [sdiff_inter_self_left] at size
  have rel : n-2+2=n := by omega
  have cost : 4*n-9+9=4*n := by omega
  have loss : 3*n-9+9=3*n := by omega
  have p := Nat.mul_le_mul_left (3*n-9) (overlapCount dist)
  have f := Nat.mul_le_mul_left (4*n-9) cap
  have v := Nat.mul_le_mul_left (4*n-9) (twoVolume (by omega : 2 ≤ n)).le
  unfold roundedCost
  linarith only [h,Nat.mul_le_mul_left (n-2) b,a,size,sphereDouble n,rel,
    congrArg (fun t => n*t) rel,p,f,v,
    congrArg (fun t => t*(twoSphere y).card) cost,
    congrArg (fun t => t*(n-2)) cost,
    congrArg (fun t => t*(n-2)) loss,
    congrArg (fun t => t*(twoSphere y ∩ twoSphere z).card) loss]

theorem exactTwoRepeated (cov : Exact 2 C) (large : 3 ≤ n) (mod3 : n%3=2) :
    (4*n-5)*2^n ≤ ((4*n-9)*volume (n-2) 2+2*(n.choose 2+1))*C.card := by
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
  have sc : Trimming S := by
    intro y
    unfold S
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨_,dist y,rfl⟩
  have tc : Trimming T := by
    intro y
    unfold T
    split
    · exact Or.inr ⟨_,dist y,rfl⟩
    · exact Or.inl rfl
  have p := repeatLower sc first mod3
  have q := repeatLower tc last mod3
  let factor := (4*n-9)*volume (n-2) 2+2*(n.choose 2+1)
  have each (y) (_ : y ∈ C) :
      2*(roundedCost (S y)+roundedCost (T y)) ≤
        2*factor + 9*((S y).card+(T y).card) := by
    unfold S T
    split
    · exact adjustedPair large mod3 (dist y)
    · rw [add_comm (roundedCost _), add_comm (card _)]
      exact adjustedPair large mod3 (dist y)
  have total := sum_le_sum each
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at total
  change _ ≤ factor*C.card
  linarith only [total,p,q]

theorem twentySixFloor : (11:ℝ)/10 < exactDensity 2 26 := by
  obtain ⟨C,cov,sz⟩ := minimum_attained (exactUniv (show 2 ≤ 26 by decide))
  have p := exactTwoRepeated cov (by decide) (by decide)
  rw [sz] at p
  change 6643777536 ≤ 29247*minimumSize 26 (Exact 2) at p
  rw [exactDensity]
  have choose : Nat.choose 26 2 = 325 := by decide
  rw [choose]
  have b : (6643777536:ℝ) ≤ 29247 * (minimumSize 26 (Exact 2):ℝ) := by exact_mod_cast p
  norm_num
  linarith only [b]

theorem noEarlyTenPercent27 (N : ℕ) (h : ∀ n ≥ N, exactDensity 2 n ≤ 11/10) : 27 ≤ N := by
  by_contra! h'
  exact twentySixFloor.not_ge (h 26 (by omega))

end
end Astra.Hamming
