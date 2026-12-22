import V88.PairFactor

/-! No invertibility hypothesis on local maps is necessary. A
diagonal slice in the opposite direction already forces the units. -/
namespace V88.Pairing
open Matrix Finset
noncomputable section

variable {K Γ H Z I : Type} [Field K] [Fintype I] [Nonempty I] [DecidableEq I]
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {r : Γ}

theorem close_unit (M : Matrix I I K) (hr : r < 1) (hm : size v (M-1) ≤ r) :
    IsUnit M := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  let R := Matrix.replicateCol I (x-y)
  have hz : M * R = 0 := by
    ext i j
    change M.mulVec (x-y) i = 0
    rw [Matrix.mulVec_sub,he,sub_self,Pi.zero_apply]
  have h0 := left_ok v R M hm hr
  rw [hz] at h0
  have heq : R = 0 := by
    by_contra hn
    have hu : size v (0 : Matrix I I K) ≤ 0 := size_le v (by simp)
    exact (size_pos v hn).not_ge (h0.trans hu)
  apply sub_eq_zero.mp
  funext i
  exact congrArg (fun m => m i i) heq

omit [Nonempty I] in
theorem unit_left (A B : Matrix I I K) (h : IsUnit (A * B)) : IsUnit A ∧ IsUnit B := by
  simp only [Matrix.isUnit_iff_isUnit_det,IsUnit.mul_iff] at h ⊢
  exact h

def raw_row (X Y : Z → Matrix I I K) : Z ⊕ Z → Double I K :=
  Sum.elim (fun w => first (X w) (Y w)) (fun w => second (X w) (Y w))

variable [Fintype Z]

def raw (A : Matrix H (Z ⊕ Z) K) (C D : Double I K)
    (X Y : H → Z → Matrix I I K) (i j : H) :=
  C * (∑ w, A i w • raw_row (X j) (Y j) w) * D

omit [Nonempty I] [DecidableEq I] in
theorem raw_eq (A : Matrix H (Z ⊕ Z) K) (C D : Double I K)
    (X Y : H → Z → Matrix I I K) (i j : H) :
    raw A C D X Y i j =
      ∑ w, A i w • (C * raw_row (X j) (Y j) w * D) := by
  simp only [raw,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

variable [Nonempty Z] [DecidableEq Z]

theorem force_units (A : Double Z K) (C D : Double I K)
    (X Y : Z ⊕ Z → Z → Matrix I I K) (hr : r < 1)
    (hu : ∀ i j, size v (raw A C D X Y i j - if i = j then 1 else 0) ≤ r) :
    IsUnit A ∧ IsUnit C ∧ IsUnit D := by
  let z := Classical.arbitrary (Z ⊕ Z)
  have hcd := close_unit v (raw A C D X Y z z) hr (by simpa using hu z z)
  rw [raw] at hcd
  obtain ⟨hl,hd⟩ := unit_left _ _ hcd
  obtain ⟨hc,_⟩ := unit_left _ _ hl
  let t := Classical.arbitrary (I ⊕ I)
  let B : Double Z K := Matrix.of fun w j => (C * raw_row (X j) (Y j) w * D) t t
  have hab (i j : Z ⊕ Z) : (A * B) i j = raw A C D X Y i j t t := by
    rw [raw_eq,Matrix.mul_apply,Matrix.sum_apply]
    rfl
  have hle : size v (A * B - 1) ≤ r := by
    apply size_le
    intro i j
    have hh := (entry v _ t t).trans (hu i j)
    rw [Matrix.sub_apply,hab]
    by_cases h : i = j <;> simpa [h,Matrix.one_apply] using hh
  exact ⟨(unit_left _ _ (close_unit v _ hr hle)).1,hc,hd⟩

theorem obstruction (A : Double Z K) (C D : Double I K)
    (X Y : Z ⊕ Z → Z → Matrix I I K) (hr : r < 1)
    (hu : ∀ i j, size v (raw A C D X Y i j - if i = j then 1 else 0) ≤ r) :
    v 8 ≤ r^2 := by
  obtain ⟨⟨A,rfl⟩,⟨C,rfl⟩,⟨D,rfl⟩⟩ := force_units v A C D X Y hr hu
  apply factor A C D X Y v hr
  intro i j
  have he : raw (↑A : Double Z K) C D X Y i j = acted (↑A : Double Z K) C D X Y i j := by
    rw [raw_eq,acted]
    apply Finset.sum_congr rfl
    intro w _
    cases w <;> rfl
  rw [← he]
  exact hu i j

end
end V88.Pairing
