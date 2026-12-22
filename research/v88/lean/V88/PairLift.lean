import V88.PairSlice
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! If a square reduces to the two crossing wires, then along every
nonzero horizontal direction there is a nonsingular vertical slice. -/
namespace V88.Pairing
open Matrix Finset
noncomputable section

variable {H V K k : Type} [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq V]
  [Field K] [CommRing k] [Nontrivial k]

omit [DecidableEq H] in
theorem primitive (R : ValuationSubring K) (x : H → K) (hx : x ≠ 0) :
    ∃ (y : H → R) (j : H) (c : K), y j = 1 ∧ (fun i => R.subtype (y i)) = c • x := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image univ (fun i => R.valuation (x i))
    ⟨i,mem_univ i⟩
  have hp : 0 < R.valuation (x j) := lt_of_lt_of_le
    (pos_iff_ne_zero.mpr ((map_ne_zero R.valuation).mpr hi)) (hj i (mem_univ i))
  have hz : x j ≠ 0 := by
    intro he
    rw [he,map_zero] at hp
    exact lt_irrefl _ hp
  have hmem (i : H) : x i / x j ∈ R := by
    rw [← R.valuation_le_one_iff,Valuation.map_div,div_le_one₀ hp]
    exact hj i (mem_univ i)
  refine ⟨fun i => ⟨_,hmem i⟩,j,(x j)⁻¹,?_,?_⟩
  · exact Subtype.ext (div_self hz)
  · funext i
    change x i / x j = (x j)⁻¹ * x i
    rw [div_eq_mul_inv,mul_comm]

/-- The diagonal entry of the normalized horizontal row selects a partner. -/
theorem through (R : ValuationSubring K) (ρ : R →+* k)
    (U : H → H → Matrix V V R)
    (red : ∀ i j, ρ.mapMatrix (U i j) = if i = j then 1 else 0)
    (x : H → K) (hx : x ≠ 0) :
    ∃ (c : K) (j : H), (∑ i, (c • x) i • R.subtype.mapMatrix (U i j)).rank =
      Fintype.card V := by
  obtain ⟨y,j,c,hj,hy⟩ := primitive R x hx
  let M := ∑ i, y i • U i j
  have hρ : ρ.mapMatrix M = 1 := by
    ext a b
    change ρ (M a b) = _
    simp only [M,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul]
    change (∑ i, ρ (y i) * ρ.mapMatrix (U i j) a b) = _
    rw [Finset.sum_eq_single j]
    · simp [hj,red]
    · intro i _ ne
      simp [red,ne]
    · simp
  have hR : R.subtype.mapMatrix M = ∑ i, R.subtype (y i) • R.subtype.mapMatrix (U i j) := by
    ext a b
    simp only [M,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,map_sum,map_mul]
  refine ⟨c,j,?_⟩
  rw [← hy,← hR]
  exact full_lift_rank R.subtype R.subtype_injective ρ M hρ

end
end V88.Pairing
