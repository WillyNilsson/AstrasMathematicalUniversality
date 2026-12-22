import V88.CoverRead

/-! Equality of the directed systems of discrepancy bounds.
This yields a norm identity by applying it in both directions. -/
namespace V88.Contact.Reading
open SixPoint Finset
noncomputable section

variable {ι J : Type*}

theorem corrected_diff (X : Reading ι) (w z : ι → ℝ) :
    X.corrected w - X.corrected z = X.degree*(X.density z-X.density w) := by
  unfold corrected
  ring

variable [DecidableEq ι]

theorem convex (X : Reading ι) (w : ι → ℝ) :
    X.corrected w = (1-τ)*(∑ i ∈ X.left, w i)+
      τ*(∑ i ∈ X.left ∪ X.right, w i) := by
  rw [corrected_eq,sum_union X.separate]
  ring

theorem directed (F : J → Reading ι)
    (many : ∀ (I : Finset ι), I.Nonempty → ∀ n : ℕ, ∃ T : Finset J, n ≤ T.card ∧
      (∀ j ∈ T, I ⊆ (F j).left) ∧
      (T : Set J).PairwiseDisjoint (fun j => (F j).rest I))
    (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    {M : ℝ} (total : ∀ U : Finset ι, ∑ i ∈ U, z i ≤ M)
    {B : ℝ} (b : 0 ≤ B) :
    (∀ j, (F j).degree*((F j).density z-(F j).density w) ≤ B) ↔
      (∀ I : Finset ι, (∑ i ∈ I, w i)-(∑ i ∈ I, z i) ≤ B) := by
  constructor
  · intro test I
    by_cases q : I.Nonempty
    · by_contra! h
      have pos := sub_pos.mpr h
      obtain ⟨n,hn⟩ := exists_nat_gt ((M - ∑ i ∈ I, z i) /
        ((∑ i ∈ I, w i)-(∑ i ∈ I, z i)-B))
      obtain ⟨T,ge,s,d⟩ := many I q n
      have hn' := (div_lt_iff₀ pos).mp (hn.trans_le (Nat.cast_le.mpr ge))
      have aux (j : J) (_ : j ∈ T) : (F j).corrected w ≤ (F j).corrected z + B := by
        linarith [corrected_diff (F j) w z,test j]
      exact hn'.not_ge (noisy F I T s d w z hw hz total aux)
    simpa [not_nonempty_iff_eq_empty.mp q] using b
  intro hi j
  rw [← corrected_diff,convex,convex]
  linarith [mul_le_mul_of_nonneg_left (hi (F j).left) (sub_nonneg.mpr τ_lt.le),
    mul_le_mul_of_nonneg_left (hi ((F j).left ∪ (F j).right)) τ_pos.le]

end
end V88.Contact.Reading
