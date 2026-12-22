import V88.TileIdeal

/-! Sort by the high letter before breaking up the complement.
Letters 0 and 1 need only be integral in sum. -/
namespace V88.ReverseCut
open Finset
noncomputable section

variable {I R S : Type} [Fintype I] [DecidableEq I] [CommRing R] [CommRing S]

def count (w : I → Fin 3) (z : Fin 3) : ℕ := ∑ i, if w i = z then 1 else 0
def mask (w : I → Fin 3) (i : I) := decide (w i = 2)
def size (p : I → Bool) : ℕ := ∑ i, if p i then 1 else 0

def part (x : I → Fin 3 → S) (w : I → Fin 3) := ∏ i, x i (w i)
def merged (x : I → Fin 3 → S) (p : I → Bool) :=
  ∏ i, if p i then x i 2 else x i 0 + x i 1

theorem fiber (x : I → Fin 3 → S) (p : I → Bool) :
    merged x p = ∑ w : I → Fin 3, if mask w = p then part x w else 0 := by
  have item (i : I) :
      (if p i then x i 2 else x i 0 + x i 1) =
       ∑ c : Fin 3, if decide (c = 2) = p i then x i c else 0 := by
    cases hp : p i <;> simp [Fin.sum_univ_three]
  unfold merged
  simp_rw [item]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  rw [Fintype.prod_ite_zero]
  simp only [part,funext_iff,mask]

theorem regroup (x : I → Fin 3 → S) (b : ℕ) :
    (∑ w, if b ≤ count w 2 then part x w else 0) =
    ∑ p, if b ≤ size p then merged x p else 0 := by
  have group (p : I → Bool) : (if b ≤ size p then merged x p else 0) =
      ∑ w, if b ≤ size p then (if mask w = p then part x w else 0) else 0 := by
    rw [fiber, Finset.sum_ite_irrel]
    simp
  simp_rw [group]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [Fintype.sum_eq_single (mask w)]
  · simp [size,mask,count]
  · intro p hp
    simp [Ne.symm hp]

omit [DecidableEq I] in
theorem group_mem (a g : I → R) {J : Ideal R} (hg : ∀ i, g i ∈ J) (p : I → Bool) :
    (∏ i, if p i then g i else a i) ∈ J^size p := by
  unfold size
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Ideal.prod_mem_prod
  intro i _
  cases hp : p i
  · simp
  · simpa using hg i

/-- The full high part, including mixed words with tiny coefficients, is integral
and divisible. No bound on a denominator occurs. -/
theorem high (φ : R →+* S) (x : I → Fin 3 → S) (a g : I → R)
    {J : Ideal R} (hg : ∀ i, g i ∈ J)
    (hu : ∀ i, x i 0 + x i 1 = φ (a i)) (hv : ∀ i, x i 2 = φ (g i)) (b : ℕ) :
    ∃ v ∈ J^b, (∑ w, if b ≤ count w 2 then part x w else 0) = φ v := by
  rw [regroup]
  refine ⟨∑ p : I → Bool, if b ≤ size p then (∏ i, if p i then g i else a i) else 0,
    Submodule.sum_mem _ (fun p _ => ?_), ?_⟩
  · split_ifs with h
    · exact Ideal.pow_le_pow_right h (group_mem a g hg p)
    · exact zero_mem _
  · rw [map_sum]
    apply sum_congr rfl
    intro p _
    split_ifs
    · simp [merged,hu,hv,apply_ite φ,map_prod]
    · simp

end
end V88.ReverseCut
