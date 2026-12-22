import Mathlib.RingTheory.Valuation.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Entrywise matrix size for an arbitrary multiplicative valuation. -/
namespace V88.Pairing
open Matrix Finset
noncomputable section

variable {K Γ I : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Fintype I] [Nonempty I] (v : Valuation K Γ)

def size (M : Matrix I I K) :=
  Finset.univ.sup' Finset.univ_nonempty (fun z : I × I => v (M z.1 z.2))

theorem entry (M : Matrix I I K) (i j : I) : v (M i j) ≤ size v M :=
  Finset.le_sup' (fun z : I × I => v (M z.1 z.2)) (Finset.mem_univ (i,j))

theorem size_le {M : Matrix I I K} {d : Γ} (h : ∀ i j, v (M i j) ≤ d) :
    size v M ≤ d :=
  Finset.sup'_le _ _ (fun z _ => h z.1 z.2)

theorem size_pos {M : Matrix I I K} (h : M ≠ 0) : 0 < size v M := by
  by_contra! hle
  apply h
  ext i j
  exact v.zero_iff.mp (le_antisymm ((entry v M i j).trans hle) zero_le)

theorem size_add (A B : Matrix I I K) :
    size v (A+B) ≤ max (size v A) (size v B) := by
  apply size_le
  intro i j
  exact (v.map_add _ _).trans (max_le_max (entry v A i j) (entry v B i j))

theorem size_sub (A B : Matrix I I K) :
    size v (A-B) ≤ max (size v A) (size v B) := by
  apply size_le
  intro i j
  exact (v.map_sub _ _).trans (max_le_max (entry v A i j) (entry v B i j))

theorem size_mul (A B : Matrix I I K) :
    size v (A*B) ≤ size v A * size v B := by
  apply size_le
  intro i j
  rw [Matrix.mul_apply]
  apply v.map_sum_le
  intro t _
  rw [map_mul]
  exact mul_le_mul (entry v A i t) (entry v B t j) zero_le zero_le

theorem size_scale (c : K) (A : Matrix I I K) :
    size v (c • A) = v c * size v A := by
  apply le_antisymm
  · apply size_le
    intro i j
    rw [Matrix.smul_apply,smul_eq_mul,map_mul]
    exact mul_le_mul_of_nonneg_left (entry v A i j) zero_le
  · obtain ⟨z,_,he⟩ := Finset.exists_max_image (Finset.univ : Finset (I × I))
      (fun z => v (A z.1 z.2)) Finset.univ_nonempty
    have hu : size v A ≤ v (A z.1 z.2) := size_le v (fun i j => he (i,j) (mem_univ _))
    refine (mul_le_mul_of_nonneg_left hu zero_le).trans ?_
    rw [← map_mul]
    exact entry v (c • A) z.1 z.2

variable {d : Γ}

theorem no_loss (A B : Matrix I I K)
    (h : size v (B-A) ≤ size v A * d) (hd : d < (1 : Γ)) :
    size v A ≤ size v B := by
  by_contra! hlt
  have hp := lt_of_le_of_lt zero_le hlt
  have hl := h.trans_lt (mul_lt_of_lt_one_right hp hd)
  have he := (size_sub v B (B-A)).trans_lt (max_lt hlt hl)
  rw [sub_sub_cancel] at he
  exact lt_irrefl _ he

variable [DecidableEq I]

theorem left_ok (A B : Matrix I I K) (h : size v (B-1) ≤ d) (hd : d < (1 : Γ)) :
    size v A ≤ size v (B*A) := by
  refine no_loss v _ _ ?_ hd
  have he := (size_mul v (B-1) A).trans (mul_le_mul_of_nonneg_right h zero_le)
  rw [Matrix.sub_mul,one_mul,mul_comm d] at he
  exact he

theorem right_ok (A B : Matrix I I K) (h : size v (B-1) ≤ d) (hd : d < (1 : Γ)) :
    size v A ≤ size v (A*B) := by
  refine no_loss v _ _ ?_ hd
  have he := (size_mul v A (B-1)).trans (mul_le_mul_of_nonneg_left h zero_le)
  rw [Matrix.mul_sub,mul_one] at he
  exact he

end
end V88.Pairing
