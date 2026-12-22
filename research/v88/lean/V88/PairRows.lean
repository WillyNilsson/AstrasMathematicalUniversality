import V88.PairPivot
import V88.PairAdapt

/-! Extract a controlled pair of output coordinates from any two
independent horizontal directions. -/
namespace V88.Pairing
open Matrix Finset
noncomputable section

variable {K Γ H I : Type} [Field K] [Fintype I] [Nonempty I] [DecidableEq I]
  [Fintype H] [DecidableEq H] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {r : Γ}

theorem close_row (U : H → H → Matrix I I K)
    (hu : ∀ i j, size v (U i j - if i = j then 1 else 0) ≤ r)
    (x : H → K) (hx : ∀ i, v (x i) ≤ 1) (j : H) :
    size v ((∑ i, x i • U i j) - x j • (1 : Matrix I I K)) ≤ r := by
  have he : x j • (1 : Matrix I I K) =
      ∑ i, x i • (if i = j then (1 : Matrix I I K) else 0) := by
    simp [smul_ite]
  rw [he,← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  apply size_le
  intro k l
  rw [Matrix.sum_apply]
  apply v.map_sum_le
  intro i _
  refine (entry v _ k l).trans ?_
  rw [size_scale]
  exact (mul_le_of_le_one_left zero_le (hx i)).trans (hu i j)

theorem rows (hr : r < 1) (U : H → H → Double I K)
    (hu : ∀ i j, size v (U i j - if i = j then 1 else 0) ≤ r)
    (C D : (Double I K)ˣ) (s t : H → K)
    (hm : ∃ i j, s i * t j - s j * t i ≠ 0)
    (X Y : H → Matrix I I K)
    (hs : ∀ j, (∑ i, s i • U i j) = change C D (first (X j) (Y j)))
    (ht : ∀ j, (∑ i, t i • U i j) = change C D (second (X j) (Y j))) :
    v 8 ≤ r^2 := by
  obtain ⟨i,j,a,b,c,d,_,hne,hx,hy,hi,hj,hk,hl⟩ := pivot v s t hm
  have f (e f : K) (hh : ∀ u, v (e*s u + f*t u) ≤ 1) (z : H) :
      size v (e • change C D (first (X z) (Y z)) + f • change C D (second (X z) (Y z))
        - (e*s z+f*t z) • (1 : Double I K)) ≤ r := by
    rw [← hs,← ht]
    have hc := close_row v U hu (fun u => e*s u + f*t u) hh z
    simp only [Finset.smul_sum,smul_smul]
    simp only [add_smul,Finset.sum_add_distrib] at hc
    rw [add_smul (e*s z)]
    exact hc
  refine adapted v hr C D a b c d hne (X i) (Y i) (X j) (Y j) ?_ ?_ ?_ ?_
  · simpa only [hi,one_smul] using f a b hx i
  · simpa only [hl,one_smul] using f c d hy j
  · simpa only [hj,zero_smul,sub_zero] using f a b hx j
  · simpa only [hk,zero_smul,sub_zero] using f c d hy i

end
end V88.Pairing
