import V88.UnitEuclid

/-! For a nondecreasing family of sets of integers whose one-step
growth includes all generators, all residues can be reached soon. -/
namespace V88.UnitRow
open Finset
noncomputable section

def residues (A : ℕ → Set ℤ) (m : ℕ) (n : ℕ) : Finset ℤ := by
  classical
  exact (Ico 0 (m:ℤ)).filter (fun a => ∃ z ∈ A n, z ≡ a [ZMOD m])

theorem member {A : ℕ → Set ℤ} {m n : ℕ} {a : ℤ} :
    a ∈ residues A m n ↔ (0 ≤ a ∧ a < m) ∧ ∃ z ∈ A n, z ≡ a [ZMOD m] := by
  classical
  simp [residues]

theorem stable {A : ℕ → Set ℤ} (mon : Monotone A) (zero : 0 ∈ A 0)
    {m : ℕ} (hm : 0 < m) : ∃ n < m, residues A m (n+1) ⊆ residues A m n := by
  classical
  by_contra! h
  have lower (n : ℕ) (le : n ≤ m) : n+1 ≤ #(residues A m n) := by
    induction n with
    | zero =>
      have mem : (0:ℤ) ∈ residues A m 0 :=
        member.mpr ⟨⟨le_rfl,by omega⟩,0,zero,Int.ModEq.refl _⟩
      exact card_pos.mpr ⟨_,mem⟩
    | succ n ih =>
      have step : residues A m n ⊆ residues A m (n+1) := by
        intro a ha
        obtain ⟨r,z,hz,e⟩ := member.mp ha
        exact member.mpr ⟨r,z,mon (Nat.le_succ n) hz,e⟩
      have strict : residues A m n ⊂ residues A m (n+1) := ⟨step,h n le⟩
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (card_lt_card strict))
  have up : #(residues A m m) ≤ m := by
    unfold residues
    simpa using card_filter_le (s := Ico 0 (m:ℤ))
      (p := fun a => ∃ z ∈ A m, z ≡ a [ZMOD m])
  exact (Nat.not_succ_le_self m) ((lower m le_rfl).trans up)

theorem one_mem (S : Set ℤ) (test : ∀ p : ℕ, 2 ≤ p → ∃ z ∈ S, ¬ (p:ℤ) ∣ z) :
    (1:ℤ) ∈ AddSubgroup.closure S := by
  obtain ⟨a,ha⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top
    Int.zmultiples_one (AddSubgroup.closure S)
  simp at ha
  have dvd (z : ℤ) (hz : z ∈ S) : a ∣ z := by
    rw [← Int.mem_zmultiples_iff,ha]
    exact AddSubgroup.subset_closure hz
  have lt : a.natAbs < 2 := by
    by_contra! h
    obtain ⟨z,hz,nd⟩ := test _ h
    exact nd (Int.natAbs_dvd.mpr (dvd z hz))
  have nz : a ≠ 0 := by
    obtain ⟨z,hz,nd⟩ := test 2 le_rfl
    rintro rfl
    have := dvd z hz
    exact nd (by rw [zero_dvd_iff.mp this]; simp)
  have he : a.natAbs = 1 := by have := Int.natAbs_pos.mpr nz; omega
  rw [← ha, ← Int.zmultiples_natAbs,he]
  simp

end
end V88.UnitRow
