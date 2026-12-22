import V88.PairBlocks

/-! The two crossed identities survive arbitrary joint vertical maps,
even those for which the maps and their inverses have large size. -/
namespace V88.Pairing
open Matrix
noncomputable section

variable {I K Γ : Type} [Fintype I] [DecidableEq I] [Field K]
  (C D : (Double I K)ˣ)

def change (A : Double I K) := (C : Double I K) * A * (D : Double I K)

theorem change_left (A B : Double I K) :
    change C C⁻¹ A * change C D B = change C D (A*B) := by
  simp only [change,mul_assoc,Units.inv_mul_cancel_left]

theorem change_right (A B : Double I K) :
    change C D A * change D⁻¹ D B = change C D (A*B) := by
  simp only [change,mul_assoc,Units.mul_inv_cancel_left]

theorem change_nonzero {A : Double I K} (ha : A ≠ 0) : change C D A ≠ 0 := by
  intro h
  have he := congrArg (fun M => (↑C⁻¹ : Double I K) * M * (↑D⁻¹ : Double I K)) h
  apply ha
  simpa only [change,mul_assoc,Units.inv_mul_cancel_left,Units.mul_inv,
    mul_one,mul_zero,zero_mul] using he

theorem pair_left (A B : Matrix I I K) :
    change C C⁻¹ (upper I K) * change C D (second A B) +
      (3:K) • (change C D (second A B) * change D⁻¹ D (lower I K)) =
      change C C⁻¹ (weight I K) * change C D (first A B) := by
  rw [change_left,change_right,change_left,← blocks_left]
  simp only [change,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul]

theorem pair_right (A B : Matrix I I K) :
    (3:K) • (change C C⁻¹ (upper I K) * change C D (second A B)) +
      change C D (second A B) * change D⁻¹ D (lower I K) =
      change C D (first A B) * change D⁻¹ D (weight I K) := by
  rw [change_left,change_right,change_right,← blocks_right]
  simp only [change,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul]

variable [Nonempty I] [LinearOrderedCommGroupWithZero Γ]

theorem joint (v : Valuation K Γ) {d : Γ} (hd : d < 1)
    (A B P Q : Matrix I I K)
    (h00 : size v (change C D (first A B) - 1) ≤ d)
    (h11 : size v (change C D (second P Q) - 1) ≤ d)
    (h01 : size v (change C D (first P Q)) ≤ d)
    (h10 : size v (change C D (second A B)) ≤ d) :
    v 8 ≤ d^2 :=
  eight v hd _ _ _ _ _ _ _ _ (change_nonzero C C⁻¹ upper_ne)
    h00 h11 h01 h10 (pair_left C D A B) (pair_right C D A B)
    (pair_left C D P Q) (pair_right C D P Q)

end
end V88.Pairing
