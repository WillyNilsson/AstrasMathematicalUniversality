import New.Seed.Tensor.Duality
import Mathlib.Analysis.Normed.Field.Basic

/-!
Weighted nonarchimedean duality on a finite list. Eliminate a pivot maximizing
the weighted value of one coordinate. The allowances are arbitrary nonnegative
real numbers and need not belong to the value group.
-/

open Finset

noncomputable section

namespace V88.Weighted

variable {K X J : Type} [Field K] (α : AbsoluteValue K ℝ) (na : IsNonarchimedean α)

/-- The weak dual test. In particular no nonzero target can pass with an empty list. -/
def Tests (s : Finset J) (w : J → ℝ) (R : J → X → K) (S : X → K) : Prop :=
  ∀ φ : (X → K) →ₗ[K] K, φ S ≠ 0 → ∃ j ∈ s, α (φ S) ≤ w j * α (φ (R j))

def Expansion (s : Finset J) (w : J → ℝ) (R : J → X → K) (S : X → K) : Prop :=
  ∃ c : J → K, (∀ j ∈ s, α (c j) ≤ w j) ∧ S = ∑ j ∈ s, c j • R j

include na

theorem sum_bound {s : Finset J} {c : J → K} {M : ℝ} (pos : 0 ≤ M)
    (bd : ∀ j ∈ s, α (c j) ≤ M) : α (∑ j ∈ s, c j) ≤ M := by
  rcases s.eq_empty_or_nonempty with h | h
  · simpa [h] using pos
  · exact (na.apply_sum_le_sup h).trans (sup'_le h _ bd)

theorem necessary {s : Finset J} {w : J → ℝ} {R : J → X → K} {S : X → K}
    (h : Expansion α s w R S) : Tests α s w R S := by
  classical
  obtain ⟨c, hc, rfl⟩ := h
  intro φ ne
  have some : s.Nonempty := by
    by_contra! h
    simp [h] at ne
  obtain ⟨k, hk, best⟩ := s.exists_max_image (fun j => w j * α (φ (R j))) some
  refine ⟨k, hk, ?_⟩
  rw [map_sum]
  have bd (j) (hj : j ∈ s) : α (φ (c j • R j)) ≤ w k * α (φ (R k)) := by
    rw [map_smul, smul_eq_mul, map_mul]
    exact (mul_le_mul_of_nonneg_right (hc j hj) (α.nonneg _)).trans (best j hj)
  exact sum_bound α na ((α.nonneg _).trans (bd k hk)) bd

/-- Elimination needs no finiteness of the ambient array or discreteness of its values. -/
theorem sufficient (s : Finset J) (w : J → ℝ) (R : J → X → K) (S : X → K)
    (hw : ∀ j ∈ s, 0 ≤ w j) (test : Tests α s w R S) :
    Expansion α s w R S := by
  classical
  induction s using Finset.strongInductionOn generalizing R S with
  | _ s ih =>
    by_cases zero : S = 0
    · exact ⟨0, by simpa using hw, by simp [zero]⟩
    obtain ⟨x, hx⟩ : ∃ x, S x ≠ 0 := by
      by_contra! all
      exact zero (funext all)
    obtain ⟨k, hk, le⟩ := test (LinearMap.proj x) hx
    obtain ⟨i, hi, best⟩ :=
      s.exists_max_image (fun j => w j * α (R j x)) ⟨k, hk⟩
    have le' : α (S x) ≤ w i * α (R i x) := le.trans (best k hk)
    have nonzero : R i x ≠ 0 := by
      intro h
      rw [h, map_zero, mul_zero] at le'
      exact (α.pos hx).not_ge le'
    let r : (X → K) →ₗ[K] K := (R i x)⁻¹ • LinearMap.proj x
    have val (v) : r v = v x / R i x := by simp [r, div_eq_mul_inv, mul_comm]
    let L : (X → K) →ₗ[K] (X → K) := LinearMap.id - r.smulRight (R i)
    have formula (v) : L v = v - r v • R i := rfl
    have kill : L (R i) = 0 := by simp [formula, val, nonzero]
    have projected : Tests α (s.erase i) w (fun j => L (R j)) (L S) := by
      intro φ hφ
      obtain ⟨j, hj, hj'⟩ := test (φ.comp L) hφ
      have diff : j ≠ i := by
        rintro rfl
        simp [kill] at hj'
        exact hφ hj'
      exact ⟨j, mem_erase.mpr ⟨diff, hj⟩, hj'⟩
    obtain ⟨c, hc, eq⟩ := ih (s.erase i) (erase_ssubset hi) (fun j => L (R j))
      (L S) (fun j hj => hw j (mem_of_mem_erase hj)) projected
    have h0 : α (r S) ≤ w i := by
      rw [val, map_div₀, div_le_iff₀ (α.pos nonzero)]
      exact le'
    have h1 : α (∑ j ∈ s.erase i, c j * r (R j)) ≤ w i := by
      refine sum_bound α na (hw i hi) ?_
      intro j hj
      rw [map_mul, val, map_div₀, ← mul_div_assoc, div_le_iff₀ (α.pos nonzero)]
      exact (mul_le_mul_of_nonneg_right (hc j hj) (α.nonneg _)).trans
        (best j (mem_of_mem_erase hj))
    let a := r S - ∑ j ∈ s.erase i, c j * r (R j)
    have ha : α a ≤ w i := by
      unfold a
      rw [sub_eq_add_neg]
      refine (na _ _).trans (max_le h0 ?_)
      rwa [α.map_neg]
    refine ⟨Function.update c i a, ?_, ?_⟩
    · intro j hj
      by_cases ji : j = i
      · simpa [ji] using ha
      · simpa [ji] using hc j (mem_erase.mpr ⟨ji, hj⟩)
    · rw [← sum_erase_add _ _ hi, Function.update_self]
      have others : ∑ j ∈ s.erase i, Function.update c i a j • R j =
          ∑ j ∈ s.erase i, c j • R j :=
        sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
      rw [others]
      simp only [formula, smul_sub, smul_smul, sum_sub_distrib, ← sum_smul] at eq
      dsimp [a]
      rw [sub_smul]
      exact sub_eq_iff_eq_add.mp eq |>.trans (by abel)

theorem iff_expansion (s : Finset J) (w : J → ℝ) (R : J → X → K) (S : X → K)
    (hw : ∀ j ∈ s, 0 ≤ w j) :
    Tests α s w R S ↔ Expansion α s w R S :=
  ⟨sufficient α na s w R S hw, necessary α na⟩

end V88.Weighted
