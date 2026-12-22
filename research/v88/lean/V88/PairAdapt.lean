import V88.PairBasis

/-! Rotating the horizontal plane preserves the binary identities
after two changes of vertical coordinates. -/
namespace V88.Pairing
open Matrix
noncomputable section

variable {K I Γ : Type} [Field K] [DecidableEq I] [Fintype I]

omit [DecidableEq I] [Fintype I] in
lemma two_inputs (a b c d : K) (h : a*d-b*c ≠ 0) (X Y : Matrix I I K) :
    ∃ A B, mix a c A B = X ∧ mix b d A B = Y := by
  let t := a*d-b*c
  refine ⟨mix (d/t) (-c/t) X Y,mix (-b/t) (a/t) X Y,?_,?_⟩
  · have he : a*(d/t)+c*(-b/t) = 1 := by
      apply Eq.trans _ (div_self h)
      unfold t
      ring
    simp only [mix,smul_add,smul_smul]
    rw [add_add_add_comm,← add_smul,← add_smul,he,one_smul,
      show a*(-c/t)+c*(a/t) = 0 by ring,zero_smul,add_zero]
  · have he : b*(-c/t)+d*(a/t) = 1 := by
      apply Eq.trans _ (div_self h)
      unfold t
      ring
    simp only [mix,smul_add,smul_smul]
    rw [add_add_add_comm,← add_smul,← add_smul,he,one_smul,
      show b*(d/t)+d*(-b/t) = 0 by ring,zero_smul,zero_add]

lemma basis_transport (C D : (Double I K)ˣ) (a b c d : K) (h : a*d-b*c ≠ 0) :
    ∃ C' D' : (Double I K)ˣ, ∀ X Y : Matrix I I K, ∃ A B,
      change C' D' (first A B) =
        a • change C D (first X Y) + b • change C D (second X Y) ∧
      change C' D' (second A B) =
        c • change C D (first X Y) + d • change C D (second X Y) := by
  have ht : a*d-c*b ≠ 0 := by rw [mul_comm c b]; exact h
  refine ⟨C * basis I a c b d ht,basis I a b c d h * D,?_⟩
  intro X Y
  obtain ⟨A,B,hX,hY⟩ := two_inputs a b c d h X Y
  have eq (R : Double I K) :
      change (C * basis I a c b d ht) (basis I a b c d h * D) R =
        change C D (frame I a c b d * R * frame I a b c d) := by
    change (↑C * frame I a c b d) * R * (frame I a b c d * ↑D) =
      ↑C * (frame I a c b d * R * frame I a b c d) * ↑D
    simp only [mul_assoc]
  refine ⟨A,B,?_,?_⟩
  · rw [eq,form_first,hX,hY]
    simp only [change,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul]
  · rw [eq,form_second,hX,hY]
    simp only [change,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul]

variable [Nonempty I] [LinearOrderedCommGroupWithZero Γ]

theorem adapted (v : Valuation K Γ) {r : Γ} (hr : r < 1) (C D : (Double I K)ˣ)
    (a b c d : K) (h : a*d-b*c ≠ 0) (X Y P Q : Matrix I I K)
    (h00 : size v (a • change C D (first X Y) + b • change C D (second X Y) - 1) ≤ r)
    (h11 : size v (c • change C D (first P Q) + d • change C D (second P Q) - 1) ≤ r)
    (h01 : size v (a • change C D (first P Q) + b • change C D (second P Q)) ≤ r)
    (h10 : size v (c • change C D (first X Y) + d • change C D (second X Y)) ≤ r) :
    v 8 ≤ r^2 := by
  obtain ⟨C',D',all⟩ := basis_transport C D a b c d h
  obtain ⟨L,M,hu,hw⟩ := all X Y
  obtain ⟨N,O,hv,hz⟩ := all P Q
  rw [← hu] at h00
  rw [← hz] at h11
  rw [← hv] at h01
  rw [← hw] at h10
  exact joint C' D' v hr L M N O h00 h11 h01 h10

end
end V88.Pairing
