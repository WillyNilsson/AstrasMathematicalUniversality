import V88.PairRows

/-! A binary pair sum with an arbitrary four-site factor.
Indices are grouped by their first bit on the first and both vertical
sites. The second site's transformation is absorbed into X and Y. -/
namespace V88.Pairing
open Matrix Finset
noncomputable section

variable {K Γ H Z I : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype H] [Fintype Z] [LinearOrderedCommGroupWithZero Γ]

def blockRow (C D : (Double I K)ˣ) (X Y : Z → Matrix I I K) : Z ⊕ Z → Double I K :=
  Sum.elim (fun w => change C D (first (X w) (Y w)))
    (fun w => change C D (second (X w) (Y w)))

def acted (A : Matrix H (Z ⊕ Z) K) (C D : (Double I K)ˣ)
    (X Y : H → Z → Matrix I I K) (i j : H) :=
  ∑ w, A i w • blockRow C D (X j) (Y j) w

theorem pull_row (A : Matrix H (Z ⊕ Z) K) (C D : (Double I K)ˣ)
    (X Y : H → Z → Matrix I I K) (s : H → K) (j : H) :
    (∑ i, s i • acted A C D X Y i j) =
      ∑ w, (vecMul s A w) • blockRow C D (X j) (Y j) w := by
  simp only [acted,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => by rw [← Finset.sum_smul]; rfl

variable [DecidableEq H] [DecidableEq Z] [Nonempty I]

theorem selected (A : Matrix H (Z ⊕ Z) K) (C D : (Double I K)ˣ)
    (X Y : H → Z → Matrix I I K)
    (v : Valuation K Γ) {r : Γ} (hr : r < 1)
    (hu : ∀ i j, size v (acted A C D X Y i j - if i = j then 1 else 0) ≤ r)
    (w : Z) (s t : H → K)
    (hs : vecMul s A = Pi.single (Sum.inl w) 1)
    (ht : vecMul t A = Pi.single (Sum.inr w) 1) :
    v 8 ≤ r^2 := by
  have hm := nonzero_minor A s t (.inl w) (.inr w) (by simp) hs ht
  apply rows v hr _ hu C D s t hm (fun j => X j w) (fun j => Y j w)
  · intro j
    rw [pull_row,hs,Finset.sum_eq_single (Sum.inl w)]
    · rw [Pi.single_eq_same,one_smul]
      rfl
    · intro u _ ne
      rw [Pi.single_eq_of_ne ne,zero_smul]
    · simp
  · intro j
    rw [pull_row,ht,Finset.sum_eq_single (Sum.inr w)]
    · rw [Pi.single_eq_same,one_smul]
      rfl
    · intro u _ ne
      rw [Pi.single_eq_of_ne ne,zero_smul]
    · simp

theorem factor [Nonempty Z] (A : (Double Z K)ˣ) (C D : (Double I K)ˣ)
    (X Y : Z ⊕ Z → Z → Matrix I I K)
    (v : Valuation K Γ) {r : Γ} (hr : r < 1)
    (hu : ∀ i j, size v (acted (↑A : Double Z K) C D X Y i j - if i = j then 1 else 0) ≤ r) :
    v 8 ≤ r^2 := by
  let w := Classical.arbitrary Z
  have hh : Function.Surjective (fun s : Z ⊕ Z → K => vecMul s (↑A : Double Z K)) := by
    intro x
    refine ⟨vecMul x (↑A⁻¹ : Double Z K),?_⟩
    dsimp only
    rw [vecMul_vecMul,Units.inv_mul,vecMul_one]
  obtain ⟨s,hs⟩ := hh (Pi.single (Sum.inl w) 1)
  obtain ⟨t,ht⟩ := hh (Pi.single (Sum.inr w) 1)
  exact selected (↑A : Double Z K) C D X Y v hr hu w s t hs ht

end
end V88.Pairing
